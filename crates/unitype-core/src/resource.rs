//! Resources: what a call uses, and what it costs in money.
//!
//! A complexity class says how cost grows. It does not say how much one call
//! takes, and two proofs in the same class can differ by a thousand times: a
//! sort on this machine and a sort on a rented GPU are both `O(n log n)`. So a
//! signature may also bound concrete quantities, each in a unit of its own:
//!
//! | Axis | Unit | Over a body |
//! |---|---|---|
//! | `cpu_ms` | milliseconds of CPU time | adds up |
//! | `gpu_ms` | milliseconds of GPU time | adds up |
//! | `wall_ms` | milliseconds from call to answer | adds up |
//! | `memory_bytes` | peak resident memory | the largest |
//! | `gpu_memory_bytes` | peak GPU memory | the largest |
//! | `input_tokens`, `output_tokens` | tokens a language model reads and writes | adds up |
//! | `cache_read_tokens`, `cache_write_tokens` | input tokens read from and written to a prompt cache | adds up |
//! | `stored_bytes` | bytes a call leaves stored | adds up |
//! | `sent_bytes`, `received_bytes` | bytes over the network, from where the proof runs | adds up |
//! | `money` | an exact decimal amount in one currency, for the call | adds up |
//! | `money_monthly` | the same, paid every month after, for what the call leaves held | adds up |
//!
//! Money comes from three places. A vendor charges a flat fee, a price per
//! unit of what a call uses (per million tokens, per gigabyte sent), or both;
//! a price per unit may be paid every month instead of once, as storage is.
//! An environment prices what is used there: machine time by the hour, and a
//! metered connection, a cell plan, by the byte each way.
//!
//! The two sides say different things, and so they are different types. A
//! signature promises: its [`Budget`] holds only maxima, and is part of what
//! the proposition is. A proof claims: its [`Usage`] holds an estimate and a
//! maximum for each axis it speaks to. An estimate is never a promise, so it is
//! never part of an address, and a signature that gives one is refused.
//!
//! Money is never a float. It is a [`Decimal`] written as a string, so that
//! `"0.00005"` hashes, compares and adds exactly.

use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::fmt;
use std::str::FromStr;

use serde::{Deserialize, Deserializer, Serialize, Serializer};

/// The most digits after the point a [`Decimal`] keeps.
///
/// Eighteen places is a billionth of a billionth of a unit, well below any
/// price anyone charges, and keeps every product and sum in range of `u128`.
pub const MAX_SCALE: u32 = 18;

/// An exact, non-negative decimal amount.
///
/// Always held in lowest terms, with no trailing zeros after the point, so that
/// `"1.50"` and `"1.5"` are one value with one canonical form.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Decimal {
    /// The digits, with the point removed.
    mantissa: u128,
    /// How many of those digits come after the point.
    scale: u32,
}

/// Why a string is not a decimal amount.
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
#[error("`{text}` is not a decimal amount: {reason}")]
pub struct DecimalError {
    text: String,
    reason: &'static str,
}

impl Decimal {
    /// Nothing.
    pub const ZERO: Decimal = Decimal {
        mantissa: 0,
        scale: 0,
    };

    /// `mantissa / 10^scale`, put in lowest terms.
    fn reduced(mut mantissa: u128, mut scale: u32) -> Decimal {
        if mantissa == 0 {
            return Decimal::ZERO;
        }
        while scale > 0 && mantissa % 10 == 0 {
            mantissa /= 10;
            scale -= 1;
        }
        Decimal { mantissa, scale }
    }

    /// A whole number.
    pub fn whole(n: u64) -> Decimal {
        Decimal::reduced(u128::from(n), 0)
    }

    /// The digits at [`MAX_SCALE`], which every decimal fits.
    fn at_max_scale(self) -> u128 {
        self.mantissa * 10u128.pow(MAX_SCALE - self.scale)
    }

    /// The sum, or `None` if it does not fit.
    pub fn checked_add(self, other: Decimal) -> Option<Decimal> {
        let sum = self.at_max_scale().checked_add(other.at_max_scale())?;
        Some(Decimal::reduced(sum, MAX_SCALE))
    }

    /// `self × num ÷ den`, rounded up to [`MAX_SCALE`] places.
    ///
    /// Rounded up because this is how a rate becomes a charge, and a ceiling
    /// worked out from a rate must never come out under what is charged.
    pub fn mul_ratio_ceil(self, num: u64, den: u64) -> Option<Decimal> {
        if den == 0 {
            return None;
        }
        let top = self.at_max_scale().checked_mul(u128::from(num))?;
        let den = u128::from(den);
        Some(Decimal::reduced(top.div_ceil(den), MAX_SCALE))
    }

    /// True for zero.
    pub fn is_zero(self) -> bool {
        self.mantissa == 0
    }
}

impl Default for Decimal {
    fn default() -> Self {
        Decimal::ZERO
    }
}

impl Ord for Decimal {
    fn cmp(&self, other: &Self) -> Ordering {
        self.at_max_scale().cmp(&other.at_max_scale())
    }
}

impl PartialOrd for Decimal {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl FromStr for Decimal {
    type Err = DecimalError;

    fn from_str(text: &str) -> Result<Self, Self::Err> {
        let fail = |reason| DecimalError {
            text: text.to_string(),
            reason,
        };
        let (whole, fraction) = match text.split_once('.') {
            Some((w, f)) => (w, f),
            None => (text, ""),
        };
        if whole.is_empty() {
            return Err(fail("it needs a digit before the point"));
        }
        if text.ends_with('.') {
            return Err(fail("it needs a digit after the point"));
        }
        if !whole
            .bytes()
            .chain(fraction.bytes())
            .all(|b| b.is_ascii_digit())
        {
            return Err(fail(
                "only digits and one point are allowed, with no sign or exponent",
            ));
        }
        let fraction = fraction.trim_end_matches('0');
        let scale = u32::try_from(fraction.len()).unwrap_or(u32::MAX);
        if scale > MAX_SCALE {
            return Err(fail("it has more than eighteen places after the point"));
        }
        let digits = format!("{whole}{fraction}");
        let mantissa: u128 = digits.parse().map_err(|_| fail("it is too large"))?;
        let value = Decimal::reduced(mantissa, scale);
        // Too large to bring to the common scale would overflow every sum.
        value
            .mantissa
            .checked_mul(10u128.pow(MAX_SCALE - value.scale))
            .ok_or_else(|| fail("it is too large"))?;
        Ok(value)
    }
}

impl fmt::Display for Decimal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let digits = self.mantissa.to_string();
        let scale = self.scale as usize;
        if scale == 0 {
            return f.write_str(&digits);
        }
        let padded = format!("{digits:0>width$}", width = scale + 1);
        let (whole, fraction) = padded.split_at(padded.len() - scale);
        write!(f, "{whole}.{fraction}")
    }
}

impl Serialize for Decimal {
    fn serialize<S: Serializer>(&self, ser: S) -> Result<S::Ok, S::Error> {
        ser.serialize_str(&self.to_string())
    }
}

impl<'de> Deserialize<'de> for Decimal {
    fn deserialize<D: Deserializer<'de>>(de: D) -> Result<Self, D::Error> {
        // A string and only a string: a JSON number would already have been
        // through a float by the time anything here saw it.
        let text = String::deserialize(de)?;
        text.parse().map_err(serde::de::Error::custom)
    }
}

/// A currency, as its ISO 4217 code: `USD`, `EUR`.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Currency(String);

impl Currency {
    /// The code.
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl FromStr for Currency {
    type Err = String;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        if s.len() == 3 && s.bytes().all(|b| b.is_ascii_uppercase()) {
            Ok(Currency(s.to_string()))
        } else {
            Err(format!(
                "`{s}` is not a currency: write its three-letter ISO 4217 code, as `USD`"
            ))
        }
    }
}

impl fmt::Display for Currency {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl Serialize for Currency {
    fn serialize<S: Serializer>(&self, ser: S) -> Result<S::Ok, S::Error> {
        ser.serialize_str(&self.0)
    }
}

impl<'de> Deserialize<'de> for Currency {
    fn deserialize<D: Deserializer<'de>>(de: D) -> Result<Self, D::Error> {
        String::deserialize(de)?
            .parse()
            .map_err(serde::de::Error::custom)
    }
}

/// An amount of money in one currency.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Money {
    /// How much.
    pub amount: Decimal,
    /// Of what.
    pub currency: Currency,
}

impl fmt::Display for Money {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} {}", self.amount, self.currency)
    }
}

/// A resource measured in whole units: everything but money.
///
/// Network bytes are counted from where the proof runs: `sent_bytes` leave
/// it and `received_bytes` arrive at it, so a metered connection prices both
/// and a cloud that charges for egress prices what its clients receive.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Axis {
    /// CPU time, in milliseconds.
    CpuMs,
    /// GPU time, in milliseconds.
    GpuMs,
    /// Time from call to answer, in milliseconds.
    WallMs,
    /// Peak resident memory, in bytes.
    MemoryBytes,
    /// Peak GPU memory, in bytes.
    GpuMemoryBytes,
    /// Tokens a language model reads, not counting those read from a cache.
    InputTokens,
    /// Tokens a language model writes.
    OutputTokens,
    /// Input tokens read from a prompt cache.
    CacheReadTokens,
    /// Input tokens written to a prompt cache.
    CacheWriteTokens,
    /// Bytes a call leaves stored when it returns.
    StoredBytes,
    /// Bytes sent over the network from where the proof runs.
    SentBytes,
    /// Bytes received over the network where the proof runs.
    ReceivedBytes,
}

impl Axis {
    /// Every axis, in the order they are written.
    pub const ALL: [Axis; 12] = [
        Axis::CpuMs,
        Axis::GpuMs,
        Axis::WallMs,
        Axis::MemoryBytes,
        Axis::GpuMemoryBytes,
        Axis::InputTokens,
        Axis::OutputTokens,
        Axis::CacheReadTokens,
        Axis::CacheWriteTokens,
        Axis::StoredBytes,
        Axis::SentBytes,
        Axis::ReceivedBytes,
    ];

    /// How many axes there are.
    pub const COUNT: usize = Axis::ALL.len();

    /// The name it is written under.
    pub fn token(self) -> &'static str {
        match self {
            Axis::CpuMs => "cpu_ms",
            Axis::GpuMs => "gpu_ms",
            Axis::WallMs => "wall_ms",
            Axis::MemoryBytes => "memory_bytes",
            Axis::GpuMemoryBytes => "gpu_memory_bytes",
            Axis::InputTokens => "input_tokens",
            Axis::OutputTokens => "output_tokens",
            Axis::CacheReadTokens => "cache_read_tokens",
            Axis::CacheWriteTokens => "cache_write_tokens",
            Axis::StoredBytes => "stored_bytes",
            Axis::SentBytes => "sent_bytes",
            Axis::ReceivedBytes => "received_bytes",
        }
    }

    /// Where this axis sits in [`Axis::ALL`].
    pub fn index(self) -> usize {
        self as usize
    }

    /// Whether calls made one after another add up on this axis.
    ///
    /// Time, tokens, bytes stored and bytes moved do. Memory is a peak: a call
    /// that has returned no longer holds what it used, so a sequence of calls
    /// needs only the most any one needs.
    pub fn adds_up(self) -> bool {
        !matches!(self, Axis::MemoryBytes | Axis::GpuMemoryBytes)
    }
}

impl fmt::Display for Axis {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.token())
    }
}

impl FromStr for Axis {
    type Err = String;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Axis::ALL
            .iter()
            .copied()
            .find(|a| a.token() == s)
            .ok_or_else(|| {
                let names: Vec<&str> = Axis::ALL.iter().map(|a| a.token()).collect();
                format!(
                    "`{s}` is not a resource: use {}, or money",
                    names.join(", ")
                )
            })
    }
}

impl Serialize for Axis {
    fn serialize<S: Serializer>(&self, ser: S) -> Result<S::Ok, S::Error> {
        ser.serialize_str(self.token())
    }
}

impl<'de> Deserialize<'de> for Axis {
    fn deserialize<D: Deserializer<'de>>(de: D) -> Result<Self, D::Error> {
        String::deserialize(de)?
            .parse()
            .map_err(serde::de::Error::custom)
    }
}

/// Which kind of money: what one call costs, or what it commits to paying
/// every month after, as storage it leaves behind does.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Payment {
    /// Paid once, for the call.
    PerCall,
    /// Paid every month from the call on, for what it leaves held.
    Monthly,
}

impl Payment {
    /// Both kinds.
    pub const ALL: [Payment; 2] = [Payment::PerCall, Payment::Monthly];

    /// The name a budget writes it under.
    pub fn token(self) -> &'static str {
        match self {
            Payment::PerCall => "money",
            Payment::Monthly => "money_monthly",
        }
    }

    /// Where this kind sits in [`Payment::ALL`].
    pub fn index(self) -> usize {
        self as usize
    }
}

impl fmt::Display for Payment {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.token())
    }
}

/// The most a proof of a proposition may use of one resource.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Ceiling {
    /// The maximum, in the axis's unit.
    pub max: u64,
}

/// The most a proof of a proposition may charge.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PriceCeiling {
    /// The maximum.
    pub max: Decimal,
    /// What it is counted in.
    pub currency: Currency,
}

impl PriceCeiling {
    /// The ceiling as an amount of money.
    pub fn money(&self) -> Money {
        Money {
            amount: self.max,
            currency: self.currency.clone(),
        }
    }
}

/// What a proposition promises a call will use at most: one ceiling for each
/// axis it bounds, and none for the rest.
///
/// Part of the proposition's address when any axis is bounded. Only maxima
/// are allowed: an estimate is what a proof expects, not what a proposition
/// promises, and writing one here is refused when the signature is read, as
/// is a name that is not an axis.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Budget {
    /// Money for one call.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub money: Option<PriceCeiling>,
    /// Money every month from the call on, for what it leaves held.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub money_monthly: Option<PriceCeiling>,
    /// The ceiling on each axis it bounds.
    #[serde(flatten)]
    pub axes: BTreeMap<Axis, Ceiling>,
}

impl Budget {
    /// True when nothing is bounded, which leaves an address as it was.
    pub fn is_empty(&self) -> bool {
        *self == Budget::default()
    }

    /// The ceiling on one axis, if there is one.
    pub fn ceiling(&self, axis: Axis) -> Option<u64> {
        self.axes.get(&axis).map(|c| c.max)
    }

    /// The ceiling on one kind of money, if there is one.
    pub fn money_ceiling(&self, payment: Payment) -> Option<&PriceCeiling> {
        match payment {
            Payment::PerCall => self.money.as_ref(),
            Payment::Monthly => self.money_monthly.as_ref(),
        }
    }
}

impl fmt::Display for Budget {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut parts: Vec<String> = self
            .axes
            .iter()
            .map(|(a, c)| format!("{a} ≤ {}", c.max))
            .collect();
        for payment in Payment::ALL {
            if let Some(money) = self.money_ceiling(payment) {
                parts.push(format!("{payment} ≤ {}", money.money()));
            }
        }
        f.write_str(&parts.join(", "))
    }
}

/// What a proof expects to use of one resource, and the most it will.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Estimate {
    /// What a typical call uses.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub est: Option<u64>,
    /// The most any call uses.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max: Option<u64>,
}

/// How often a rate is paid, when it is paid again and again for one call.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Period {
    /// Every month, as storage is.
    Month,
}

/// A price for so many units of one resource: `{"price": "3", "per": 1000000}`
/// is 3 for every million.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UnitRate {
    /// What `per` units cost.
    pub price: Decimal,
    /// How many units the price is for: a million tokens, a billion bytes.
    #[serde(default = "one", skip_serializing_if = "is_one")]
    pub per: u64,
    /// Set when the price is paid again every period for as long as the units
    /// are held, as stored bytes are; absent, it is paid once, for the call.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub each: Option<Period>,
}

fn one() -> u64 {
    1
}

fn is_one(n: &u64) -> bool {
    *n == 1
}

impl UnitRate {
    /// What `units` of the resource cost, rounded up.
    fn cost(&self, units: u64) -> Option<Decimal> {
        self.price.mul_ratio_ceil(units, self.per)
    }

    fn payment(&self) -> Payment {
        match self.each {
            Some(Period::Month) => Payment::Monthly,
            None => Payment::PerCall,
        }
    }
}

impl fmt::Display for UnitRate {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.price)?;
        if self.per != 1 {
            write!(f, " per {}", self.per)?;
        }
        if self.each == Some(Period::Month) {
            f.write_str(" a month")?;
        }
        Ok(())
    }
}

/// Rates that make sense: each per a positive number of units, and only on an
/// axis that adds up, since a peak is not used up by being reached.
fn rate_problems(rates: &BTreeMap<Axis, UnitRate>) -> Vec<String> {
    let mut out = Vec::new();
    for (axis, rate) in rates {
        if rate.per == 0 {
            out.push(format!(
                "prices {axis} per 0 units, which is no price at all"
            ));
        }
        if !axis.adds_up() {
            out.push(format!(
                "prices {axis}, which is a peak rather than something used up, so it has no price per unit"
            ));
        }
    }
    out
}

/// What a proof is charged by whoever runs it: a flat fee for the call, a
/// price per unit of what it uses, or both.
///
/// This is the vendor's price list: an API's fee per request, a language
/// model's price per million tokens, a store's price per gigabyte a month. The
/// cost of the machine or the connection it runs on comes from the
/// environment's [`Rates`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Charge {
    /// The flat fee for a typical call.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub est: Option<Decimal>,
    /// The most the flat fee for any call is.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max: Option<Decimal>,
    /// What it is counted in.
    pub currency: Currency,
    /// Who charges it, when it is someone else.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub vendor: Option<String>,
    /// The price per unit of each resource it charges for.
    #[serde(flatten)]
    pub rates: BTreeMap<Axis, UnitRate>,
}

impl Charge {
    /// The flat fee, typical and most. A charge with rates and no fee charges
    /// only by its rates; one with neither has said nothing about its fee.
    fn fee(&self) -> (Option<Decimal>, Option<Decimal>) {
        if self.est.is_none() && self.max.is_none() && !self.rates.is_empty() {
            return (Some(Decimal::ZERO), Some(Decimal::ZERO));
        }
        // An estimate falls back to the maximum where only that is given.
        (self.est.or(self.max), self.max)
    }
}

/// What a proof claims a call uses, axis by axis, and what it is charged.
///
/// The proof's own claim, declared where it is registered, and not verified
/// there. Conformance runs measure what they can and say when a claim was
/// exceeded.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Usage {
    /// The vendor's charge.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub money: Option<Charge>,
    /// The claim on each axis it speaks to.
    #[serde(flatten)]
    pub axes: BTreeMap<Axis, Estimate>,
}

impl Usage {
    /// True when nothing is claimed.
    pub fn is_empty(&self) -> bool {
        *self == Usage::default()
    }

    /// The claim on one axis, if there is one.
    pub fn on(&self, axis: Axis) -> Option<&Estimate> {
        self.axes.get(&axis)
    }

    /// Claims that contradict themselves: an estimate over its own maximum, or
    /// a rate that makes no sense.
    pub fn problems(&self) -> Vec<String> {
        let mut out = Vec::new();
        for (axis, estimate) in &self.axes {
            if let Estimate {
                est: Some(est),
                max: Some(max),
            } = estimate
            {
                if est > max {
                    out.push(format!(
                        "estimates {est} for {axis}, more than its own maximum of {max}"
                    ));
                }
            }
        }
        if let Some(charge) = &self.money {
            if let (Some(est), Some(max)) = (charge.est, charge.max) {
                if est > max {
                    out.push(format!(
                        "estimates {est} for money, more than its own maximum of {max}"
                    ));
                }
            }
            out.extend(rate_problems(&charge.rates));
        }
        out
    }

    /// What a call costs in money: the vendor's fee and rates, and the
    /// environment's rates for the machine time and the connection it uses.
    ///
    /// `Ok(None)` when nothing is said about money at all: no charge and no
    /// rates. An `est` or `max` of `None` in the answer means that part of the
    /// price cannot be worked out, because a quantity it is priced on was not
    /// stated. Refused when the charge and the environment's rates are in
    /// different currencies, which cannot be added without an exchange rate
    /// nobody gave.
    pub fn price(&self, environment: Option<&Rates>) -> Result<Option<Price>, String> {
        let currency = match (&self.money, environment) {
            (None, None) => return Ok(None),
            (Some(charge), Some(rates)) if charge.currency != rates.currency => {
                return Err(format!(
                    "charges in {} but runs where use is priced in {}",
                    charge.currency, rates.currency
                ));
            }
            (Some(charge), _) => charge.currency.clone(),
            (None, Some(rates)) => rates.currency.clone(),
        };

        let (fee_est, fee_max) = self
            .money
            .as_ref()
            .map_or((Some(Decimal::ZERO), Some(Decimal::ZERO)), Charge::fee);
        // Typical and most, for each kind of payment.
        let mut est = [fee_est, Some(Decimal::ZERO)];
        let mut max = [fee_max, Some(Decimal::ZERO)];

        let vendor = self.money.iter().flat_map(|c| c.rates.iter());
        let machine = environment.into_iter().flat_map(Rates::all);
        for (axis, rate) in vendor.map(|(a, r)| (*a, r.clone())).chain(machine) {
            let claim = self.on(axis);
            let at = rate.payment().index();
            let typical = claim
                .and_then(|e| e.est.or(e.max))
                .and_then(|n| rate.cost(n));
            let most = claim.and_then(|e| e.max).and_then(|n| rate.cost(n));
            est[at] = add(est[at], typical);
            max[at] = add(max[at], most);
        }

        Ok(Some(Price {
            est: est[0],
            max: max[0],
            monthly_est: est[1],
            monthly_max: max[1],
            currency,
        }))
    }
}

fn add(a: Option<Decimal>, b: Option<Decimal>) -> Option<Decimal> {
    a?.checked_add(b?)
}

const MS_PER_HOUR: u64 = 3_600_000;

impl fmt::Display for Usage {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let show = |est: Option<String>, max: Option<String>| match (est, max) {
            (Some(e), Some(m)) => format!("~{e}, ≤ {m}"),
            (Some(e), None) => format!("~{e}"),
            (None, Some(m)) => format!("≤ {m}"),
            (None, None) => "unstated".to_string(),
        };
        let mut parts: Vec<String> = self
            .axes
            .iter()
            .map(|(a, e)| {
                format!(
                    "{a} {}",
                    show(e.est.map(|n| n.to_string()), e.max.map(|n| n.to_string()))
                )
            })
            .collect();
        if let Some(c) = &self.money {
            if c.est.is_some() || c.max.is_some() {
                parts.push(format!(
                    "money {} {}",
                    show(c.est.map(|n| n.to_string()), c.max.map(|n| n.to_string())),
                    c.currency
                ));
            }
            for (axis, rate) in &c.rates {
                parts.push(format!("{axis} at {rate} {}", c.currency));
            }
        }
        f.write_str(&parts.join(", "))
    }
}

/// What a call costs in money, all told.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Price {
    /// What a typical call costs, if that can be worked out.
    pub est: Option<Decimal>,
    /// The most any call costs, if that can be worked out.
    pub max: Option<Decimal>,
    /// What a typical call commits to paying every month after, for what it
    /// leaves held. Zero when nothing it uses is priced by the month.
    pub monthly_est: Option<Decimal>,
    /// The most any call commits to paying every month after.
    pub monthly_max: Option<Decimal>,
    /// What it is counted in.
    pub currency: Currency,
}

impl Price {
    /// The typical and most of one kind of payment.
    pub fn of(&self, payment: Payment) -> (Option<Decimal>, Option<Decimal>) {
        match payment {
            Payment::PerCall => (self.est, self.max),
            Payment::Monthly => (self.monthly_est, self.monthly_max),
        }
    }
}

/// What using things costs in an environment: its machine time, and its
/// connection when that is metered.
///
/// A proof that runs on hardware someone pays for, or over a connection that
/// charges by the byte, as a cell connection does, costs what it uses there,
/// and the price of a call follows from its claims without anyone having to
/// work it out by hand.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Rates {
    /// What the rates are counted in.
    pub currency: Currency,
    /// The price of an hour of CPU time.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cpu_hour: Option<Decimal>,
    /// The price of an hour of GPU time.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub gpu_hour: Option<Decimal>,
    /// The price per unit of anything else used here: `sent_bytes` and
    /// `received_bytes` on a metered connection, say.
    #[serde(flatten)]
    pub per_unit: BTreeMap<Axis, UnitRate>,
}

impl Rates {
    /// Every rate, with the hourly ones put per millisecond.
    pub fn all(&self) -> impl Iterator<Item = (Axis, UnitRate)> + '_ {
        let hourly = [(Axis::CpuMs, self.cpu_hour), (Axis::GpuMs, self.gpu_hour)]
            .into_iter()
            .filter_map(|(axis, price)| {
                price.map(|price| {
                    (
                        axis,
                        UnitRate {
                            price,
                            per: MS_PER_HOUR,
                            each: None,
                        },
                    )
                })
            });
        hourly.chain(self.per_unit.iter().map(|(a, r)| (*a, r.clone())))
    }

    /// Rates that make no sense, or that price CPU or GPU time twice.
    pub fn problems(&self) -> Vec<String> {
        let mut out = rate_problems(&self.per_unit);
        for (axis, hourly) in [(Axis::CpuMs, self.cpu_hour), (Axis::GpuMs, self.gpu_hour)] {
            if hourly.is_some() && self.per_unit.contains_key(&axis) {
                out.push(format!(
                    "prices {axis} both by the hour and per unit; say it once"
                ));
            }
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn d(s: &str) -> Decimal {
        s.parse().expect("a decimal")
    }

    #[test]
    fn a_decimal_has_one_written_form() {
        assert_eq!(d("1.50").to_string(), "1.5");
        assert_eq!(d("0.00005").to_string(), "0.00005");
        assert_eq!(d("007").to_string(), "7");
        assert_eq!(d("0.000").to_string(), "0");
        assert_eq!(d("1.50"), d("1.5"));
    }

    #[test]
    fn a_decimal_refuses_what_is_not_one() {
        for bad in [
            "",
            "-1",
            "1e-5",
            ".5",
            "5.",
            "1.2.3",
            "0.0000000000000000001",
            "x",
        ] {
            assert!(bad.parse::<Decimal>().is_err(), "{bad} should be refused");
        }
    }

    #[test]
    fn a_decimal_is_read_only_from_a_string() {
        assert!(serde_json::from_str::<Decimal>("0.5").is_err());
        assert_eq!(
            serde_json::from_str::<Decimal>(r#""0.5""#).unwrap(),
            d("0.5")
        );
    }

    #[test]
    fn decimals_compare_and_add_exactly() {
        assert!(d("0.00005") < d("0.0001"));
        assert_eq!(d("0.1").checked_add(d("0.2")).unwrap(), d("0.3"));
    }

    #[test]
    fn a_rate_becomes_a_charge_rounded_up() {
        // An hour at 3.6 is a thousandth a millisecond.
        assert_eq!(
            d("3.6").mul_ratio_ceil(5, 3_600_000).unwrap(),
            d("0.000005")
        );
        // A third of the smallest unit is still a whole one.
        assert_eq!(
            d("0.000000000000000001").mul_ratio_ceil(1, 3).unwrap(),
            d("0.000000000000000001")
        );
    }

    #[test]
    fn a_signature_cannot_give_an_estimate() {
        let refused = serde_json::from_str::<Budget>(r#"{"cpu_ms":{"est":2,"max":20}}"#);
        assert!(refused.is_err());
        let misspelt = serde_json::from_str::<Budget>(r#"{"cpu":{"max":20}}"#);
        assert!(misspelt.is_err());
    }

    #[test]
    fn a_price_is_the_fee_and_the_machine_time() {
        let usage: Usage = serde_json::from_str(
            r#"{"cpu_ms":{"est":1000,"max":3600000},
                "money":{"est":"0.00005","max":"0.0001","currency":"USD"}}"#,
        )
        .unwrap();
        let rates: Rates =
            serde_json::from_str(r#"{"currency":"USD","cpu_hour":"0.036"}"#).unwrap();
        let price = usage.price(Some(&rates)).unwrap().unwrap();
        // A second of CPU at 0.036 an hour is 0.00001.
        assert_eq!(price.est, Some(d("0.00006")));
        assert_eq!(price.max, Some(d("0.0361")));

        let eur: Rates = serde_json::from_str(r#"{"currency":"EUR","cpu_hour":"1"}"#).unwrap();
        assert!(
            usage.price(Some(&eur)).is_err(),
            "no exchange rate was given"
        );
    }

    #[test]
    fn a_price_that_depends_on_something_unstated_has_no_maximum() {
        let usage: Usage = serde_json::from_str(r#"{"gpu_ms":{"est":40}}"#).unwrap();
        let rates: Rates = serde_json::from_str(r#"{"currency":"USD","gpu_hour":"2.5"}"#).unwrap();
        let price = usage.price(Some(&rates)).unwrap().unwrap();
        assert!(price.est.is_some());
        assert_eq!(price.max, None);
        assert_eq!(Usage::default().price(None).unwrap(), None);
    }

    #[test]
    fn an_estimate_over_its_own_maximum_is_a_problem() {
        let usage: Usage = serde_json::from_str(r#"{"cpu_ms":{"est":30,"max":20}}"#).unwrap();
        assert_eq!(usage.problems().len(), 1);
    }
}

/// What one call was seen to use. An axis is present only where something
/// measured it: the dispatcher times every call, and a proof reached over the
/// subprocess protocol may report what it used, CPU time and memory from a
/// harness, tokens from a language model's own count.
///
/// Read leniently: a name that is not an axis, or a value that is not a whole
/// number, is left out rather than refused, since a measurement is a
/// courtesy and a proof's answer should not fail over one.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize)]
#[serde(transparent)]
pub struct Measured(BTreeMap<Axis, u64>);

impl<'de> Deserialize<'de> for Measured {
    fn deserialize<D: Deserializer<'de>>(de: D) -> Result<Self, D::Error> {
        let raw = BTreeMap::<String, serde_json::Value>::deserialize(de)?;
        Ok(Measured(
            raw.into_iter()
                .filter_map(|(k, v)| Some((k.parse().ok()?, v.as_u64()?)))
                .collect(),
        ))
    }
}

impl Measured {
    /// What was measured on one axis, if anything was.
    pub fn on(&self, axis: Axis) -> Option<u64> {
        self.0.get(&axis).copied()
    }

    /// Records a measurement.
    pub fn set(&mut self, axis: Axis, value: u64) {
        self.0.insert(axis, value);
    }

    /// Each axis on which this call used more than a proof claims it ever
    /// does: the claim was wrong.
    pub fn overruns(&self, claimed: &Usage) -> Vec<String> {
        self.0
            .iter()
            .filter_map(|(&axis, &used)| {
                let max = claimed.on(axis)?.max?;
                (used > max)
                    .then(|| format!("used {used} {axis}, more than the {max} it claims at most"))
            })
            .collect()
    }
}

#[cfg(test)]
mod measured_tests {
    use super::*;

    #[test]
    fn a_measurement_over_a_claimed_maximum_is_an_overrun() {
        let claimed: Usage =
            serde_json::from_str(r#"{"cpu_ms":{"est":2,"max":20},"memory_bytes":{"est":10}}"#)
                .unwrap();
        let measured: Measured = serde_json::from_str(
            r#"{"cpu_ms":25,"memory_bytes":1000000,"wall_ms":3,"widgets":4,"gpu_ms":-1}"#,
        )
        .unwrap();
        assert_eq!(measured.on(Axis::WallMs), Some(3));
        assert_eq!(
            measured.on(Axis::GpuMs),
            None,
            "not a whole number, so left out"
        );
        assert_eq!(
            measured.overruns(&claimed),
            vec!["used 25 cpu_ms, more than the 20 it claims at most".to_string()],
            "an estimate is not a promise, and an axis with no maximum has nothing to overrun"
        );
    }
}

#[cfg(test)]
mod pricing_tests {
    use super::*;

    fn d(s: &str) -> Decimal {
        s.parse().expect("a decimal")
    }

    #[test]
    fn a_language_model_is_priced_by_the_million_tokens() {
        // 3 a million in, 15 a million out, a tenth of the input price for
        // tokens read from the cache.
        let usage: Usage = serde_json::from_str(
            r#"{"input_tokens":{"est":2000,"max":200000},
                "output_tokens":{"est":500,"max":4096},
                "cache_read_tokens":{"est":10000,"max":100000},
                "money":{"currency":"USD","vendor":"example model API",
                         "input_tokens":{"price":"3","per":1000000},
                         "output_tokens":{"price":"15","per":1000000},
                         "cache_read_tokens":{"price":"0.3","per":1000000}}}"#,
        )
        .unwrap();
        assert!(usage.problems().is_empty(), "{:?}", usage.problems());
        let price = usage.price(None).unwrap().unwrap();
        // 2000 × 3e-6 + 500 × 15e-6 + 10000 × 0.3e-6
        assert_eq!(price.est, Some(d("0.0165")));
        // 200000 × 3e-6 + 4096 × 15e-6 + 100000 × 0.3e-6
        assert_eq!(price.max, Some(d("0.69144")));
        assert_eq!(price.monthly_max, Some(Decimal::ZERO));
    }

    #[test]
    fn a_rate_on_a_quantity_with_no_maximum_leaves_the_maximum_unknown() {
        // Nothing caps the output, so nothing caps the price.
        let usage: Usage = serde_json::from_str(
            r#"{"output_tokens":{"est":500},
                "money":{"currency":"USD","output_tokens":{"price":"15","per":1000000}}}"#,
        )
        .unwrap();
        let price = usage.price(None).unwrap().unwrap();
        assert_eq!(price.est, Some(d("0.0075")));
        assert_eq!(price.max, None);
    }

    #[test]
    fn storage_is_a_fee_now_and_a_price_every_month() {
        // A request fee, 0.023 a gigabyte a month held, 0.09 a gigabyte sent.
        let usage: Usage = serde_json::from_str(
            r#"{"stored_bytes":{"est":1000000,"max":5000000000},
                "sent_bytes":{"est":0,"max":0},
                "money":{"est":"0.000005","max":"0.000005","currency":"USD",
                         "stored_bytes":{"price":"0.023","per":1000000000,"each":"month"},
                         "sent_bytes":{"price":"0.09","per":1000000000}}}"#,
        )
        .unwrap();
        let price = usage.price(None).unwrap().unwrap();
        assert_eq!(
            price.of(Payment::PerCall),
            (Some(d("0.000005")), Some(d("0.000005")))
        );
        assert_eq!(price.monthly_est, Some(d("0.000023")));
        assert_eq!(price.monthly_max, Some(d("0.115")));
    }

    #[test]
    fn a_metered_connection_prices_bytes_both_ways_where_the_proof_runs() {
        // A cell plan at 10 a gigabyte, whichever way the bytes go.
        let cell: Rates = serde_json::from_str(
            r#"{"currency":"USD",
                "sent_bytes":{"price":"10","per":1000000000},
                "received_bytes":{"price":"10","per":1000000000}}"#,
        )
        .unwrap();
        assert!(cell.problems().is_empty());
        let fetch: Usage = serde_json::from_str(
            r#"{"sent_bytes":{"est":500,"max":2000},
                "received_bytes":{"est":50000,"max":1000000}}"#,
        )
        .unwrap();
        let price = fetch.price(Some(&cell)).unwrap().unwrap();
        assert_eq!(price.est, Some(d("0.000505")));
        assert_eq!(price.max, Some(d("0.01002")));
        // The same fetch where the connection is not metered costs nothing to
        // say, and so has no price.
        assert_eq!(fetch.price(None).unwrap(), None);
    }

    #[test]
    fn rates_that_make_no_sense_are_problems() {
        let usage: Usage = serde_json::from_str(
            r#"{"money":{"currency":"USD",
                         "memory_bytes":{"price":"1"},
                         "sent_bytes":{"price":"1","per":0}}}"#,
        )
        .unwrap();
        assert_eq!(usage.problems().len(), 2, "{:?}", usage.problems());
        let twice: Rates = serde_json::from_str(
            r#"{"currency":"USD","cpu_hour":"1","cpu_ms":{"price":"1","per":3600000}}"#,
        )
        .unwrap();
        assert_eq!(twice.problems().len(), 1);
        assert!(serde_json::from_str::<Usage>(r#"{"tokens":{"est":1}}"#).is_err());
    }
}
