//! Restrictions a bounded type puts on values beyond what a plain type says.
//!
//! Three kinds exist. A string may be restricted to the strings a regular
//! expression matches in full. A string may say what it is written in: a
//! human language, named by its BCP 47 tag (`str[lang "es"]`), or a
//! programming language, named by a lowercase name (`str[code "python"]`). A
//! future may be restricted to a window of time in which its value must be
//! delivered. Patterns and windows are checked where a value crosses a
//! boundary, the way a bound on an integer is; a language cannot be read off
//! the text, so it is part of the type's identity and is never checked against
//! a value. None of them is reasoned about by the checker beyond what it can
//! decide cheaply: a literal string is tested against its pattern, two windows
//! are compared as intervals, and two languages by their tags. Whether two
//! patterns accept the same strings is not decided, so one pattern fits
//! another only when they are the same text.

/// Whether `text` matches `pattern` in full, not just somewhere inside it.
///
/// The pattern is written in Rust's `regex` syntax. It is anchored at both
/// ends, so `[a-z]+` admits `abc` and refuses `abc1`.
pub fn full_match(pattern: &str, text: &str) -> Result<bool, regex::Error> {
    let anchored = regex::Regex::new(&format!("^(?:{pattern})$"))?;
    Ok(anchored.is_match(text))
}

/// Whether `tag` has the shape of a BCP 47 language tag: a primary language
/// subtag of two to three letters (or five to eight, which the registry
/// reserves) and then subtags of one to eight letters or digits, separated by
/// hyphens. `es`, `pt-BR`, `zh-Hant-TW` and `sr-Latn` all have it. The tag is
/// not looked up in the IANA registry: that it is well formed is what the
/// type can promise.
pub fn is_lang_tag(tag: &str) -> bool {
    let mut subtags = tag.split('-');
    let Some(primary) = subtags.next() else {
        return false;
    };
    let primary_ok =
        matches!(primary.len(), 2..=3 | 5..=8) && primary.chars().all(|c| c.is_ascii_alphabetic());
    primary_ok
        && subtags
            .all(|s| (1..=8).contains(&s.len()) && s.chars().all(|c| c.is_ascii_alphanumeric()))
}

/// A language tag in the case BCP 47 recommends, so that `ES-mx` and `es-MX`
/// are one type: the language lowercase, a four-letter script in title case,
/// a two-letter or three-digit region uppercase, everything else lowercase.
/// Subtags after a singleton (`x-…`, `u-…`) are left lowercase.
pub fn normalize_lang_tag(tag: &str) -> String {
    let mut out = Vec::new();
    let mut after_singleton = false;
    for (i, subtag) in tag.split('-').enumerate() {
        let lower = subtag.to_ascii_lowercase();
        let cased = if i == 0 || after_singleton {
            lower
        } else if subtag.len() == 1 {
            after_singleton = true;
            lower
        } else if subtag.len() == 4 && subtag.chars().all(|c| c.is_ascii_alphabetic()) {
            let mut chars = lower.chars();
            chars
                .next()
                .map(|c| c.to_ascii_uppercase().to_string() + chars.as_str())
                .unwrap_or_default()
        } else if (subtag.len() == 2 && subtag.chars().all(|c| c.is_ascii_alphabetic()))
            || (subtag.len() == 3 && subtag.chars().all(|c| c.is_ascii_digit()))
        {
            lower.to_ascii_uppercase()
        } else {
            lower
        };
        out.push(cased);
    }
    out.join("-")
}

/// Whether text in the language `have` is text in the language `want`: the
/// same tag, or a more specific one, so Mexican Spanish (`es-MX`) is Spanish
/// (`es`) but Spanish is not Mexican Spanish. This is the basic filtering of
/// RFC 4647, on whole subtags, compared without regard to case.
pub fn lang_within(have: &str, want: &str) -> bool {
    let (have, want) = (have.to_ascii_lowercase(), want.to_ascii_lowercase());
    have == want
        || have
            .strip_prefix(&want)
            .is_some_and(|rest| rest.starts_with('-'))
}

/// Whether `name` can name a programming language: lowercase letters, digits
/// and `+ # . _ -`, starting with a letter, as `python`, `rust`, `c++`, `c#`
/// and `objective-c` do. The name is the language's own common name, folded to
/// lowercase; unitype keeps no list of them.
pub fn is_code_name(name: &str) -> bool {
    let mut chars = name.chars();
    chars.next().is_some_and(|c| c.is_ascii_alphabetic())
        && chars.all(|c| c.is_ascii_alphanumeric() || "+#._-".contains(c))
}

/// A programming language's name in the one case it is compared in.
pub fn normalize_code_name(name: &str) -> String {
    name.to_ascii_lowercase()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_pattern_must_cover_the_whole_string() {
        assert!(full_match("[a-z]+", "abc").unwrap());
        assert!(!full_match("[a-z]+", "abc1").unwrap());
        assert!(!full_match("[a-z]+", "1abc").unwrap());
    }

    #[test]
    fn alternation_is_anchored_as_a_whole() {
        assert!(full_match("cat|dog", "dog").unwrap());
        assert!(!full_match("cat|dog", "cats").unwrap());
    }

    #[test]
    fn a_pattern_that_does_not_compile_says_so() {
        assert!(full_match("(", "x").is_err());
    }

    #[test]
    fn language_tags_are_checked_for_shape_not_looked_up() {
        for good in [
            "en",
            "es",
            "pt-BR",
            "zh-Hant-TW",
            "sr-Latn",
            "es-419",
            "en-x-pirate",
        ] {
            assert!(is_lang_tag(good), "{good}");
        }
        for bad in [
            "",
            "e",
            "english language",
            "es_MX",
            "es-",
            "-es",
            "1x",
            "es-toolongsubtag",
        ] {
            assert!(!is_lang_tag(bad), "{bad}");
        }
    }

    #[test]
    fn language_tags_take_the_case_bcp47_recommends() {
        assert_eq!(normalize_lang_tag("ES-mx"), "es-MX");
        assert_eq!(normalize_lang_tag("zh-hant-tw"), "zh-Hant-TW");
        assert_eq!(normalize_lang_tag("es-419"), "es-419");
        assert_eq!(normalize_lang_tag("en-X-Pirate"), "en-x-pirate");
    }

    #[test]
    fn a_regional_language_is_within_its_language_and_not_the_reverse() {
        assert!(lang_within("es-MX", "es"));
        assert!(lang_within("es", "es"));
        assert!(lang_within("ES", "es"));
        assert!(!lang_within("es", "es-MX"));
        assert!(!lang_within("est", "es"));
        assert!(!lang_within("en", "es"));
    }

    #[test]
    fn programming_languages_go_by_their_common_names() {
        for good in [
            "python",
            "rust",
            "c++",
            "c#",
            "objective-c",
            "f#",
            "python3",
        ] {
            assert!(is_code_name(good), "{good}");
        }
        for bad in ["", "3d", "rust lang", "py/thon"] {
            assert!(!is_code_name(bad), "{bad}");
        }
        assert_eq!(normalize_code_name("Rust"), "rust");
    }
}
