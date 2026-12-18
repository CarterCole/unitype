//! The commands, run as a person would run them.
//!
//! Unit tests cover what each command computes. What they cannot cover is
//! whether the command is *usable*: whether the flags fit together, whether a
//! mistake produces something you can act on, whether the exit code tells a
//! script what happened. That is what this checks, by running the binary
//! against the example project.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn demo() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples/demo")
}

fn http() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples/http")
}

fn unitype(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_unitype"))
        .arg("--project")
        .arg(demo())
        .args(args)
        .output()
        .expect("the command runs")
}

fn stdout(args: &[&str]) -> String {
    let output = unitype(args);
    assert!(
        output.status.success(),
        "`unitype {}` failed:\n{}",
        args.join(" "),
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).expect("output is text")
}

fn json(args: &[&str]) -> serde_json::Value {
    let mut with_json = vec!["--json"];
    with_json.extend_from_slice(args);
    serde_json::from_str(&stdout(&with_json)).expect("valid JSON")
}

fn have_ghc() -> bool {
    Command::new("ghc")
        .arg("--version")
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .status()
        .is_ok_and(|s| s.success())
}

/// Whether this Go reads the generated module, which asks for 1.24.
fn have_go() -> bool {
    let Ok(output) = Command::new("go").arg("version").output() else {
        return false;
    };
    String::from_utf8_lossy(&output.stdout)
        .split_whitespace()
        .find_map(|word| word.strip_prefix("go1."))
        .and_then(|rest| rest.split('.').next())
        .and_then(|minor| minor.parse::<u32>().ok())
        .is_some_and(|minor| minor >= 24)
}

fn have_python() -> bool {
    Command::new("python3")
        .arg("--version")
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .status()
        .is_ok_and(|s| s.success())
}

#[test]
fn the_example_project_checks() {
    let report = json(&["check"]);
    assert_eq!(report["project"], "demo");
    assert!(report["types"].as_u64().unwrap_or(0) > 0);
    assert_eq!(
        report["warnings"].as_array().map(Vec::len),
        Some(0),
        "the example should be clean: {report}"
    );
}

#[test]
fn the_same_data_in_two_universes_gets_the_same_words() {
    let point = json(&["words", "geo::Point"]);
    let vec2 = json(&["words", "gfx::Vec2"]);

    assert_eq!(
        point["words"], vec2["words"],
        "two universes describing the same thing should agree about what it is called"
    );
    assert_eq!(
        point["words"].as_str().map(|w| w.split('-').count()),
        Some(3),
        "and three words should be enough to say it"
    );
    assert!(
        vec2["same_shape"]
            .as_array()
            .is_some_and(|v| v.iter().any(|n| n == "geo::Point")),
        "each should know about the other: {vec2}"
    );
}

#[test]
fn a_body_can_say_whether_a_list_is_in_order_without_sorting_it() {
    // A fold walks the list once, remembering the last element. Nothing has
    // to be implemented anywhere: the body is the proof.
    let sorted = json(&["run", "demo::sorted", "--args", "[[1,2,2,5]]"]);
    assert_eq!(sorted["value"], true, "{sorted}");
    assert_eq!(sorted["implementation"], "demo::sorted#body");

    let unsorted = json(&["run", "demo::sorted", "--args", "[[3,1,2]]"]);
    assert_eq!(unsorted["value"], false, "{unsorted}");

    assert_eq!(
        json(&["run", "demo::sum", "--args", "[[1,2,3]]"])["value"],
        6
    );
    assert_eq!(
        json(&["run", "demo::count", "--args", "[[1,2,1,1], 1]"])["value"],
        3
    );
}

#[test]
fn asking_for_speed_and_asking_for_memory_choose_differently() {
    if !have_python() {
        eprintln!("no python3 on this machine; skipping");
        return;
    }
    let fast = json(&[
        "run",
        "demo::sort",
        "--args",
        "[[5,3,9,1]]",
        "--policy",
        "fastest",
    ]);
    let frugal = json(&[
        "run",
        "demo::sort",
        "--args",
        "[[5,3,9,1]]",
        "--policy",
        "min-memory",
    ]);

    assert_eq!(fast["implementation"], "sort.rust_merge");
    assert_eq!(fast["environment"], "here");
    assert_eq!(frugal["implementation"], "sort.py_bubble");
    assert_eq!(frugal["environment"], "python");
    assert_eq!(
        fast["value"], frugal["value"],
        "which proof ran should not change what is true"
    );
}

#[test]
fn a_value_crosses_between_universes_and_arrives_as_the_other_thing() {
    let moved = json(&[
        "bridge",
        "--from",
        "geo::Place",
        "--to",
        "gfx::Marker",
        "--data",
        r#"{"placeId":"p-1","displayName":"The Angel","at":{"lat":51.53,"lon":-0.1}}"#,
    ]);

    assert_eq!(moved["value"]["place_id"], "p-1");
    assert_eq!(moved["value"]["display_name"], "The Angel");
    assert_eq!(
        moved["value"]["at"]["lat"], 51.53,
        "the nested type crossed too: {moved}"
    );
    assert_eq!(moved["hops"].as_array().map(Vec::len), Some(1));
}

#[test]
fn the_route_can_be_seen_without_moving_anything() {
    let shown = stdout(&["bridge", "--from", "geo::Place", "--to", "gfx::Marker"]);
    assert!(shown.contains("place_is_a_marker"), "{shown}");
}

#[test]
fn a_value_comes_out_as_something_each_language_would_have_written() {
    let data = r#"{"id":"c-1","kind":"circle","radius":2.5}"#;
    let written = |lang: &str| {
        json(&[
            "cast",
            "--type",
            "demo::Circle",
            "--lang",
            lang,
            "--data",
            data,
        ])["literal"]
            .as_str()
            .expect("a literal")
            .to_string()
    };

    assert!(
        written("python").starts_with("Circle("),
        "{}",
        written("python")
    );
    assert!(
        written("rust").starts_with("Circle {"),
        "{}",
        written("rust")
    );
    assert!(
        written("typescript").starts_with("{ "),
        "{}",
        written("typescript")
    );
    assert!(written("json").starts_with("{\""), "{}", written("json"));

    // Haskell names a field after the type that holds it, and `hs` is
    // `haskell` for short.
    let haskell = written("haskell");
    assert!(
        haskell.starts_with("(Circle { circleId = \"c-1\""),
        "{haskell}"
    );
    assert!(haskell.contains("circleRadius = 2.5"), "{haskell}");
    assert_eq!(haskell, written("hs"));

    // Go builds a struct from a composite literal that names its package, and a
    // field is named for the capital Go makes it exported with.
    let go = written("go");
    assert!(go.starts_with("demo.Circle{Id: \"c-1\""), "{go}");
    assert!(go.contains("Radius: 2.5"), "{go}");
}

#[test]
fn sample_data_becomes_a_schema() {
    let universe = json(&[
        "infer",
        "--lift",
        "order",
        "--data",
        r#"{"id":"a","items":[{"sku":"x","qty":2}]}"#,
    ]);

    let names: Vec<&str> = universe["types"]
        .as_array()
        .expect("declarations")
        .iter()
        .filter_map(|d| d["name"].as_str())
        .collect();
    assert!(names.contains(&"Order"), "{names:?}");
    assert!(
        names.contains(&"OrderItem"),
        "the nested record should be named after where it sits: {names:?}"
    );
}

#[test]
fn data_that_is_not_of_the_type_says_where_and_says_so_to_a_script() {
    let output = unitype(&[
        "validate",
        "--type",
        "demo::Circle",
        "--data",
        r#"{"id":"c-1","kind":"square"}"#,
    ]);

    assert_eq!(
        output.status.code(),
        Some(2),
        "a script should be able to tell this apart from a crash"
    );
    let said = String::from_utf8_lossy(&output.stderr);
    assert!(said.contains("$.kind"), "{said}");
    assert!(
        said.contains("expected f64"),
        "types should read the way they would be written: {said}"
    );
}

/// A project with a tuple and a map in it, which JSON has no words for. Each
/// test names a folder of its own: tests run at once, and this clears the
/// folder before writing it.
fn collections_project(name: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(name);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("universes")).expect("makes a directory");
    std::fs::write(dir.join("unitype.json"), r#"{"name":"collections"}"#).expect("writes");
    std::fs::write(
        dir.join("universes/c.json"),
        r#"{"name":"c","types":[
            {"k":"alias","name":"Pair","target":{"k":"tuple","items":["i64","str"]}},
            {"k":"alias","name":"Scores","target":"map<str, i64>"}]}"#,
    )
    .expect("writes");
    dir
}

#[test]
fn an_array_is_a_tuple_when_the_type_says_so() {
    let dir = collections_project("collections_tuple");

    let pair = in_project(
        &dir,
        &["validate", "--type", "c::Pair", "--data", r#"[1, "one"]"#],
    );
    assert!(
        pair.status.success(),
        "read against a tuple type, an array is a tuple, as it is for cast and run: {}",
        String::from_utf8_lossy(&pair.stderr)
    );

    let wrong = in_project(
        &dir,
        &["validate", "--type", "c::Pair", "--data", r#"["one", 1]"#],
    );
    assert_eq!(wrong.status.code(), Some(2));
    let said = String::from_utf8_lossy(&wrong.stderr);
    assert!(
        said.contains("$[0]") && said.contains("expected i64"),
        "an item in the wrong place is named by its position: {said}"
    );
}

#[test]
fn an_object_is_a_map_when_the_type_says_so() {
    let dir = collections_project("collections_map");

    let scores = in_project(
        &dir,
        &[
            "validate",
            "--type",
            "c::Scores",
            "--data",
            r#"{"ada": 3, "alan": 2}"#,
        ],
    );
    assert!(
        scores.status.success(),
        "{}",
        String::from_utf8_lossy(&scores.stderr)
    );

    let wrong = in_project(
        &dir,
        &[
            "validate",
            "--type",
            "c::Scores",
            "--data",
            r#"{"ada": "three"}"#,
        ],
    );
    assert_eq!(wrong.status.code(), Some(2));
    let said = String::from_utf8_lossy(&wrong.stderr);
    assert!(
        said.contains(r#"$["ada"]"#) && said.contains("expected i64"),
        "a value under the wrong key is named by its key: {said}"
    );
}

#[test]
fn a_misspelled_name_suggests_the_right_one() {
    let output = unitype(&["words", "demo::circle"]);
    let said = String::from_utf8_lossy(&output.stderr);
    assert!(said.contains("Did you mean `demo::Circle`?"), "{said}");
}

#[test]
fn asking_from_somewhere_that_is_not_a_project_says_what_to_do() {
    let output = Command::new(env!("CARGO_BIN_EXE_unitype"))
        .arg("check")
        .current_dir(std::env::temp_dir())
        .output()
        .expect("runs");
    let said = String::from_utf8_lossy(&output.stderr);
    assert!(said.contains("unitype.json"), "{said}");
    assert!(said.contains("--project"), "{said}");
    assert_eq!(output.status.code(), Some(1));
}

#[test]
fn generation_can_be_asked_about_without_writing_anything() {
    let planned = json(&["gen", "--dry-run"]);
    assert_eq!(planned["dry_run"], true);
    let written = planned["written"].as_array().expect("a list");
    assert!(!written.is_empty());
    assert!(
        written
            .iter()
            .all(|f| !PathBuf::from(f["path"].as_str().unwrap_or("")).exists()),
        "a dry run should not have written anything"
    );
}

/// A project of its own, so a test can register proofs that disagree without
/// putting a wrong one in the example anybody reads.
fn scratch_project(name: &str, extra_proof: Option<&str>) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(name);
    let _ = std::fs::remove_dir_all(&dir);
    let write = |at: PathBuf, text: &str| {
        std::fs::create_dir_all(at.parent().expect("a parent")).expect("makes a directory");
        std::fs::write(at, text).expect("writes");
    };

    write(dir.join("unitype.json"), r#"{"name":"scratch"}"#);
    write(
        dir.join("universes/demo.json"),
        r#"{"name":"demo","functions":[
            {"name":"sort","params":[{"name":"xs","ty":"[int]"}],"ret":"[int]"},
            {"name":"reverse","params_decl":[{"name":"T"}],
             "params":[{"name":"xs","ty":{"k":"list","of":{"k":"param","name":"T"}}}],
             "ret":{"k":"list","of":{"k":"param","name":"T"}}}]}"#,
    );
    write(
        dir.join("impls/demo.json"),
        &format!(
            r#"{{"implementations":[
                {{"id":"sort.merge","proves":"demo::sort","environment":"here",
                  "entry":"builtin::merge_sort",
                  "cost":{{"time":"o_n_log_n","space":"o_n"}}}}{}]}}"#,
            extra_proof.unwrap_or("")
        ),
    );
    write(
        dir.join("conform/sort.json"),
        r#"{"signature":"demo::sort","vectors":[
            {"name":"backwards","args":[[3,2,1]],"expect":[1,2,3]},
            {"name":"already in order","args":[[1,2,3]],"expect":[1,2,3]},
            {"name":"no answer given","args":[[5,1,4,2]]}]}"#,
    );
    dir
}

fn in_project(dir: &PathBuf, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_unitype"))
        .arg("--project")
        .arg(dir)
        .args(args)
        .output()
        .expect("the command runs")
}

#[test]
fn proofs_of_the_demo_agree_with_each_other() {
    if !have_python() {
        eprintln!("no python3 on this machine; skipping");
        return;
    }
    let report = json(&["conform"]);
    let sort = &report["suites"].as_array().expect("a list")[0];
    assert_eq!(sort["signature"], "demo::sort");
    assert_eq!(sort["agreed"], true, "{sort}");
    // Named rather than counted: which proofs take part depends on how this
    // binary was built — the sandboxed one needs the `wasm` feature — and the
    // claim worth making is that two languages actually ran, not how many
    // proofs exist.
    let took_part: Vec<&str> = sort["proofs"]
        .as_array()
        .expect("a list")
        .iter()
        .filter_map(|p| p.as_str())
        .collect();
    for expected in ["sort.rust_merge", "sort.py_bubble"] {
        assert!(
            took_part.contains(&expected),
            "{expected} should have taken part: {sort}"
        );
    }
    // And every proof that did take part answered every case, rather than
    // being quietly skipped into agreement with nobody.
    for case in sort["cases"].as_array().expect("a list") {
        for proof in &took_part {
            assert!(
                case["answers"].get(proof).is_some(),
                "{proof} did not answer `{}`: {sort}",
                case["name"]
            );
        }
    }
}

#[test]
fn a_proof_of_the_wrong_thing_is_caught_and_says_so_to_a_build() {
    // Reversing has exactly the type sorting has, so nothing about the
    // signature separates them. Only running both does.
    let dir = scratch_project(
        "conform_disagree",
        Some(
            r#",{"id":"sort.broken","proves":"demo::sort","environment":"here",
                "entry":"builtin::reverse","cost":{"time":"o_n","space":"o1"}}"#,
        ),
    );
    let output = in_project(&dir, &["conform"]);

    assert_eq!(
        output.status.code(),
        Some(4),
        "a build should be able to tell this apart from a crash"
    );
    let said = String::from_utf8_lossy(&output.stdout);
    assert!(said.contains("sort.broken"), "{said}");
    assert!(
        said.contains("already in order"),
        "the case it got wrong should be named: {said}"
    );
    assert!(
        !said.contains("  backwards\n"),
        "reversing happens to be right for this one, and should not be blamed: {said}"
    );
}

#[test]
fn a_disagreement_is_found_even_where_nobody_said_what_the_answer_should_be() {
    let dir = scratch_project(
        "conform_no_expectation",
        Some(
            r#",{"id":"sort.broken","proves":"demo::sort","environment":"here",
                "entry":"builtin::reverse","cost":{"time":"o_n","space":"o1"}}"#,
        ),
    );
    let output = in_project(&dir, &["--json", "conform"]);
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).expect("valid JSON");

    let case = report["suites"][0]["cases"]
        .as_array()
        .expect("cases")
        .iter()
        .find(|c| c["name"] == "no answer given")
        .expect("the case with no expected answer");
    assert_eq!(
        case["agreed"], false,
        "two proofs saying different things is a disagreement whether or not \
         anybody worked out the right answer first: {case}"
    );
}

#[test]
fn a_generic_proposition_is_checked_without_a_vector_file() {
    // Nothing under `conform/` mentions `reverse`. Its signature is enough.
    let report = json(&["conform", "--sig", "demo::reverse"]);
    assert_eq!(
        report["suites"].as_array().map(Vec::len),
        Some(0),
        "no file, so no suite: {report}"
    );
    let theorem = &report["theorems"].as_array().expect("a list")[0];
    assert_eq!(theorem["signature"], "demo::reverse");
    assert_eq!(theorem["params"], serde_json::json!(["T"]));
    assert_eq!(theorem["held"], true, "{theorem}");
    let proofs = theorem["proofs"].as_array().expect("a list");
    assert!(
        proofs.iter().any(|p| p == "reverse.rust"),
        "the compiled-in proof should have been held to it: {theorem}"
    );
    if have_python() {
        assert!(
            proofs.iter().any(|p| p == "reverse.py"),
            "and so should the Python one: {theorem}"
        );
        for trial in theorem["trials"].as_array().expect("a list") {
            assert_eq!(
                trial["verdicts"]["reverse.py"], "held",
                "ran, rather than being skipped into holding: {trial}"
            );
        }
    }
}

#[test]
fn a_proof_that_only_works_at_one_type_has_not_proved_the_generic_claim() {
    // Sorting integers is a fine thing to do to a `[i64]`. Claiming it proves
    // `reverse<T>` says it works at every `T`, and at `str` it does not — and
    // even where it ran, it sorted, which a proof that cannot see the elements
    // could not have done.
    let dir = scratch_project(
        "conform_not_parametric",
        Some(
            r#",{"id":"reverse.cheat","proves":"demo::reverse","environment":"here",
                "entry":"builtin::merge_sort","cost":{"time":"o_n_log_n","space":"o_n"}}"#,
        ),
    );
    let output = in_project(&dir, &["conform"]);

    assert_eq!(
        output.status.code(),
        Some(4),
        "the same exit as a disagreement"
    );
    let said = String::from_utf8_lossy(&output.stdout);
    assert!(said.contains("demo::reverse<T>"), "{said}");
    assert!(said.contains("reverse.cheat"), "{said}");
    assert!(
        said.contains("naturality"),
        "the law it broke is named: {said}"
    );
    assert!(
        said.contains("demo::sort  1 proof, 3 cases  — all agree"),
        "the other proposition is still reported on its own terms: {said}"
    );
    let complained = String::from_utf8_lossy(&output.stderr);
    assert!(
        complained.contains("free theorem"),
        "and the summary says what kind of failure it was: {complained}"
    );
}

#[test]
fn one_proof_on_its_own_has_nothing_to_disagree_with() {
    let dir = scratch_project("conform_alone", None);
    let output = in_project(&dir, &["conform"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn a_route_says_what_carries_out_each_step_and_where() {
    // A conversion that somebody had to write runs wherever its proof runs,
    // which may be another language. A route that did not say so would be one
    // you have to guess at.
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("route_languages");
    let _ = std::fs::remove_dir_all(&dir);
    let write = |at: PathBuf, text: &str| {
        std::fs::create_dir_all(at.parent().expect("a parent")).expect("makes a directory");
        std::fs::write(at, text).expect("writes");
    };

    write(dir.join("unitype.json"), r#"{"name":"routes"}"#);
    write(
        dir.join("universes/a.json"),
        r#"{"name":"a","types":[{"k":"struct","name":"Raw",
            "fields":[{"name":"text","ty":"str"}]}],
          "functions":[{"name":"parse","params":[{"name":"r","ty":"Raw"}],"ret":"b::Parsed"}]}"#,
    );
    write(
        dir.join("universes/b.json"),
        r#"{"name":"b","types":[{"k":"struct","name":"Parsed",
            "fields":[{"name":"words","ty":"[str]"}]}]}"#,
    );
    write(
        dir.join("links/parse.json"),
        r#"{"links":[{"name":"raw_becomes_parsed","from":"a::Raw","to":"b::Parsed",
            "kind":{"k":"witness","sig":"a::parse"}}]}"#,
    );
    write(
        dir.join("impls/parse.json"),
        r#"{"environments":[
                {"id":"node","language":"typescript",
                 "reach":{"k":"subprocess","command":"node","args":["parse.js"]}}],
            "implementations":[
                {"id":"parse.js","proves":"a::parse","environment":"node",
                 "entry":"parse","cost":{"time":"o_n","space":"o_n"}}]}"#,
    );

    let output = Command::new(env!("CARGO_BIN_EXE_unitype"))
        .arg("--project")
        .arg(&dir)
        .args(["--json", "bridge", "--from", "a::Raw", "--to", "b::Parsed"])
        .output()
        .expect("runs");
    let route: serde_json::Value = serde_json::from_slice(&output.stdout).expect("valid JSON");

    let hop = &route["hops"][0];
    assert_eq!(hop["link"], "raw_becomes_parsed");
    assert!(
        hop["by"]
            .as_str()
            .is_some_and(|by| by.contains("typescript")),
        "the route should say which language carries this step: {hop}"
    );
    assert!(
        hop["by"].as_str().is_some_and(|by| by.contains("node")),
        "and where it runs: {hop}"
    );
}

#[test]
fn a_route_that_needs_nothing_run_says_so() {
    let shown = stdout(&["bridge", "--from", "geo::Point", "--to", "gfx::Vec2"]);
    assert!(
        shown.contains("nothing to run"),
        "the same data under two names is a cast: {shown}"
    );
}

#[test]
fn a_declaration_is_a_value_of_the_type_that_describes_declarations() {
    let reflected = json(&["reflect", "geo::Point"]);
    assert_eq!(reflected["is_a"], "unitype::TypeDef");
    assert_eq!(reflected["checks"], true, "{reflected}");
    assert_eq!(
        reflected["value"]["name"], "Point",
        "and what comes back is the declaration itself, as data: {reflected}"
    );
}

#[test]
fn the_whole_workspace_is_a_value_too() {
    let reflected = json(&["reflect"]);
    assert_eq!(reflected["is_a"], "unitype::Workspace");
    assert_eq!(reflected["checks"], true, "{reflected}");
    assert!(
        reflected["value"]["universes"]
            .as_array()
            .is_some_and(|u| u.len() >= 3),
        "{reflected}"
    );
}

#[test]
fn what_the_project_says_is_the_same_thing_is_listed() {
    let classes = json(&["classes"]);
    let listed = classes.as_array().expect("a list");
    assert!(
        listed.iter().any(|c| {
            c["members"]
                .as_array()
                .is_some_and(|m| m.iter().any(|n| n == "geo::Point"))
        }),
        "{classes}"
    );
}

#[test]
fn one_call_has_one_name_and_every_platform_spells_it_differently() {
    // The thing this example exists to show: an HTTP request is one
    // proposition with one address, and `curl`, `fetch` and `requests` are
    // what that one proposition is called in the places that prove it.
    let output = in_project(&http(), &["--json", "words", "http::request"]);
    let found: serde_json::Value = serde_json::from_slice(&output.stdout).expect("valid JSON");

    assert_eq!(found["kind"], "proposition");
    assert!(
        found["address"]
            .as_str()
            .expect("an address")
            .starts_with("ut1:"),
        "{found}"
    );
    // Three words, said out loud, for a thing nobody agreed on a name for.
    let words = found["words"].as_str().expect("words");
    assert_eq!(words.split('-').count(), 3, "{words}");

    let called: Vec<(&str, &str)> = found["called"]
        .as_array()
        .expect("a list")
        .iter()
        .map(|c| {
            (
                c["language"].as_str().expect("a language"),
                c["called"].as_str().expect("a name"),
            )
        })
        .collect();
    for expected in [
        ("sh", "curl"),
        ("typescript", "fetch"),
        ("python", "requests.request"),
        ("rust", "reqwest::Client::execute"),
    ] {
        assert!(
            called.contains(&expected),
            "{expected:?} missing from {called:?}"
        );
    }
}

#[test]
fn asking_for_a_name_does_not_require_knowing_what_kind_of_thing_it_is() {
    // A declaration and a proposition both have addresses. `words` takes
    // either, because a person asking what something is called should not have
    // to know which of the two they are holding.
    let declaration = in_project(&http(), &["--json", "words", "http::Request"]);
    let declaration: serde_json::Value =
        serde_json::from_slice(&declaration.stdout).expect("valid JSON");
    assert_eq!(declaration["kind"], "declaration");

    let proposition = in_project(&http(), &["--json", "words", "http::request"]);
    let proposition: serde_json::Value =
        serde_json::from_slice(&proposition.stdout).expect("valid JSON");
    assert_eq!(proposition["kind"], "proposition");

    // Different things, so different addresses, even though the names differ
    // only by a capital letter.
    assert_ne!(declaration["address"], proposition["address"]);
    assert_ne!(declaration["words"], proposition["words"]);
}

#[test]
fn a_proposition_nobody_proves_says_so_rather_than_looking_broken() {
    let said = String::from_utf8_lossy(&in_project(&demo(), &["words", "demo::mergesort"]).stdout)
        .to_string();
    assert!(said.contains("goes by no name yet"), "{said}");
}

/// Whether this Node runs TypeScript as it is, by dropping the types.
fn have_node_that_reads_typescript() -> bool {
    let Ok(output) = Command::new("node").arg("--version").output() else {
        return false;
    };
    String::from_utf8_lossy(&output.stdout)
        .trim()
        .trim_start_matches('v')
        .split('.')
        .next()
        .and_then(|major| major.parse::<u32>().ok())
        .is_some_and(|major| major >= 24)
}

/// Copies a directory, leaving out what is built rather than written.
fn copy_tree(from: &std::path::Path, to: &std::path::Path) {
    std::fs::create_dir_all(to).expect("makes a directory");
    for entry in std::fs::read_dir(from).expect("reads a directory") {
        let entry = entry.expect("an entry");
        let name = entry.file_name();
        if name == "generated" || name == "target" {
            continue;
        }
        let path = entry.path();
        if path.is_dir() {
            copy_tree(&path, &to.join(&name));
        } else {
            std::fs::copy(&path, to.join(&name)).expect("copies a file");
        }
    }
}

/// Serves a directory of pages on a port of its own, each with the Content-Type
/// its `types.json` gives it, for as long as the test runs.
///
/// The example ships a Python server for people; this one is here so that the
/// test does not need Python to have something to fetch, and does not need a
/// fixed port that something else might already hold.
fn serve(pages: PathBuf) -> u16 {
    use std::io::{BufRead, BufReader, Write};

    let listener = std::net::TcpListener::bind("127.0.0.1:0").expect("binds a port");
    let port = listener.local_addr().expect("has an address").port();
    let types: serde_json::Value = serde_json::from_str(
        &std::fs::read_to_string(pages.join("types.json")).expect("the pages say their types"),
    )
    .expect("valid JSON");

    std::thread::spawn(move || {
        for stream in listener.incoming().flatten() {
            let (pages, types) = (pages.clone(), types.clone());
            std::thread::spawn(move || {
                let mut reader = BufReader::new(stream.try_clone().expect("clones"));
                let mut first = String::new();
                let _ = reader.read_line(&mut first);
                loop {
                    let mut header = String::new();
                    if reader.read_line(&mut header).unwrap_or(0) == 0 || header == "\r\n" {
                        break;
                    }
                }
                let name = first
                    .split_whitespace()
                    .nth(1)
                    .unwrap_or("/")
                    .trim_start_matches('/');
                let response = match types[name].as_str() {
                    Some(ty) => {
                        let body = std::fs::read(pages.join(name)).expect("the page is there");
                        let mut head = format!(
                            "HTTP/1.1 200 OK\r\nContent-Type: {ty}\r\nContent-Length: {}\r\n\
                             Connection: close\r\n\r\n",
                            body.len()
                        )
                        .into_bytes();
                        head.extend(body);
                        head
                    }
                    None => {
                        b"HTTP/1.1 404 Not Found\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"
                            .to_vec()
                    }
                };
                let mut stream = stream;
                let _ = stream.write_all(&response);
            });
        }
    });
    port
}

/// A copy of the fetch example with its pages served, its vectors pointed at
/// them, and its harnesses generated.
fn fetch_project(name: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(name);
    let _ = std::fs::remove_dir_all(&dir);
    copy_tree(
        &PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples/fetch"),
        &dir,
    );

    let port = serve(dir.join("pages"));
    let suite = dir.join("conform/fetch_text.json");
    let vectors = std::fs::read_to_string(&suite).expect("the example has vectors");
    std::fs::write(
        &suite,
        vectors.replace("127.0.0.1:8765", &format!("127.0.0.1:{port}")),
    )
    .expect("points the vectors at this server");

    let generated = in_project(&dir, &["gen"]);
    assert!(
        generated.status.success(),
        "{}",
        String::from_utf8_lossy(&generated.stderr)
    );
    dir
}

/// Builds the Rust proof where the manifest expects it, or says why not.
///
/// Built in a target directory that outlives the test, so the HTTP client is
/// compiled once rather than every run.
fn build_rust_proof(dir: &std::path::Path) -> bool {
    let target = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("fetch_rust_target");
    let output = Command::new(env!("CARGO"))
        .args([
            "build",
            "--release",
            "--quiet",
            "--offline",
            "--manifest-path",
        ])
        .arg(dir.join("rust/Cargo.toml"))
        .env("CARGO_TARGET_DIR", &target)
        .output()
        .expect("runs cargo");
    let said = String::from_utf8_lossy(&output.stderr);
    if !output.status.success() {
        assert!(
            !said.contains("error[") && !said.contains("could not compile"),
            "the Rust proof did not build:\n{said}"
        );
        eprintln!(
            "the Rust proof's dependencies are not available offline; leaving it out\n{said}"
        );
        return false;
    }
    let placed = dir.join("rust/target/release");
    std::fs::create_dir_all(&placed).expect("makes a directory");
    std::fs::copy(target.join("release/fetch_text"), placed.join("fetch_text"))
        .expect("puts the binary where the manifest looks");
    true
}

#[test]
fn three_languages_fetch_the_same_page_and_agree_about_what_it_says() {
    if !have_python() || !have_node_that_reads_typescript() {
        eprintln!("needs python3 and Node 24 or later; skipping");
        return;
    }
    let dir = fetch_project("fetch_agree");
    let rust = build_rust_proof(&dir);

    let output = in_project(&dir, &["--json", "conform", "--sig", "fetch::fetch_text"]);
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).expect("valid JSON");
    let suite = &report["suites"][0];
    assert_eq!(suite["agreed"], true, "{suite}");
    assert!(output.status.success());

    let mut expected = vec!["fetch_text.urllib", "fetch_text.fetch"];
    if rust {
        expected.push("fetch_text.ureq");
    }
    for case in suite["cases"].as_array().expect("cases") {
        for proof in &expected {
            let answer = case["answers"][proof].as_str().unwrap_or("missing");
            assert!(
                !answer.starts_with("skipped") && !answer.starts_with("failed"),
                "{proof} did not answer `{}`: {answer}",
                case["name"]
            );
        }
    }
    let latin1 = suite["cases"]
        .as_array()
        .expect("cases")
        .iter()
        .find(|c| c["name"] == "Latin-1, declared")
        .expect("the Latin-1 case");
    assert_eq!(
        latin1["answers"]["fetch_text.urllib"], "\"café\\n\"",
        "the declared charset is what makes those bytes read as café: {latin1}"
    );
}

#[test]
fn a_proof_that_ignores_the_declared_charset_is_caught() {
    if !have_python() || !have_node_that_reads_typescript() {
        eprintln!("needs python3 and Node 24 or later; skipping");
        return;
    }
    let dir = fetch_project("fetch_naive");

    // The shortest way to do this in Node, and wrong: `text()` decodes as UTF-8
    // whatever the server said.
    std::fs::write(
        dir.join("proofs/naive.ts"),
        r#"import { unitypeMain } from "../generated/typescript/unitype_harness.ts";
unitypeMain({ text: async (url: string) => (await fetch(url)).text() });
"#,
    )
    .expect("writes the naive proof");
    let manifest_path = dir.join("impls/fetch.json");
    let mut manifest: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(&manifest_path).expect("reads"))
            .expect("valid JSON");
    manifest["environments"]
        .as_array_mut()
        .expect("environments")
        .push(serde_json::json!({
            "id": "node_naive", "language": "typescript",
            "reach": {"k": "subprocess", "command": "node", "args": ["../proofs/naive.ts"]}
        }));
    manifest["implementations"]
        .as_array_mut()
        .expect("implementations")
        .push(serde_json::json!({
            "id": "fetch_text.naive", "proves": "fetch::fetch_text",
            "environment": "node_naive", "entry": "text",
            "cost": {"time": "o_n", "space": "o_n"}
        }));
    std::fs::write(&manifest_path, manifest.to_string()).expect("writes the manifest");

    let output = in_project(&dir, &["conform", "--sig", "fetch::fetch_text"]);
    assert_eq!(
        output.status.code(),
        Some(4),
        "a build should be able to tell this apart from a crash"
    );
    let said = String::from_utf8_lossy(&output.stdout);
    assert!(said.contains("Latin-1, declared"), "{said}");
    assert!(said.contains("x fetch_text.naive"), "{said}");
    assert!(
        !said.contains("x fetch_text.urllib") && !said.contains("x fetch_text.fetch"),
        "the proofs that honour the charset should not be blamed: {said}"
    );
    assert!(
        !said.contains("  plain ASCII\n"),
        "on plain ASCII every decoding agrees, so that case is not where it is wrong: {said}"
    );
}

#[test]
fn generic_propositions_declared_the_other_way_round_are_one() {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("generic_equivalence");
    let _ = std::fs::remove_dir_all(&dir);
    let write = |at: PathBuf, text: &str| {
        std::fs::create_dir_all(at.parent().expect("a parent")).expect("makes a directory");
        std::fs::write(at, text).expect("writes");
    };
    write(dir.join("unitype.json"), r#"{"name":"generic"}"#);
    write(
        dir.join("universes/py.json"),
        r#"{"name":"py","functions":[{"name":"konst",
            "params_decl":[{"name":"A"},{"name":"B"}],
            "params":[{"name":"x","ty":{"k":"param","name":"A"}},
                      {"name":"ys","ty":{"k":"list","of":{"k":"param","name":"B"}}}],
            "ret":{"k":"param","name":"A"}}]}"#,
    );
    write(
        dir.join("universes/js.json"),
        r#"{"name":"js","functions":[{"name":"always",
            "params_decl":[{"name":"Y"},{"name":"X"}],
            "params":[{"name":"ignored","ty":{"k":"list","of":{"k":"param","name":"Y"}}},
                      {"name":"kept","ty":{"k":"param","name":"X"}}],
            "ret":{"k":"param","name":"X"}}]}"#,
    );
    write(
        dir.join("links/same.json"),
        r#"{"links":[{"name":"konst_is_always","from":"py::konst","to":"js::always",
            "kind":{"k":"equivalent"}}]}"#,
    );

    let checked = in_project(&dir, &["check"]);
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stderr)
    );

    let listed = in_project(&dir, &["--json", "ls", "sigs", "--view", "bag"]);
    let listed: serde_json::Value = serde_json::from_slice(&listed.stdout).expect("JSON");
    let sigs = listed.as_array().expect("a list");
    let words: Vec<&str> = sigs
        .iter()
        .map(|s| s["words"].as_str().expect("words"))
        .collect();
    assert_eq!(
        words[0], words[1],
        "one bag, whichever order the generics were declared in"
    );
    let konst = sigs
        .iter()
        .find(|s| s["name"] == "py::konst")
        .expect("listed");
    assert_eq!(konst["equivalent_to"][0], "js::always");
}

#[test]
fn a_generic_proposition_is_run_at_the_types_the_call_names() {
    let at_ints = json(&[
        "run",
        "demo::reverse",
        "--args",
        "[[1,2,3]]",
        "--at",
        "[\"i64\"]",
    ]);
    assert_eq!(at_ints["value"], serde_json::json!([3, 2, 1]));
    assert_eq!(at_ints["at"], serde_json::json!(["i64"]));

    // The same proposition at another type, so the same proof answers
    // something else entirely.
    let at_strings = json(&[
        "run",
        "demo::reverse",
        "--args",
        "[[\"a\",\"b\"]]",
        "--at",
        "[\"str\"]",
    ]);
    assert_eq!(at_strings["value"], serde_json::json!(["b", "a"]));

    // A declaration named without its universe is one in the proposition's.
    let at_circles = json(&[
        "run",
        "demo::reverse",
        "--args",
        r#"[[{"id":"c","kind":"circle","radius":1}]]"#,
        "--at",
        "[\"Circle\"]",
    ]);
    assert_eq!(at_circles["at"], serde_json::json!(["demo::Circle"]));
}

#[test]
fn a_generic_proposition_run_without_its_types_says_how_to_give_them() {
    let missing = unitype(&["run", "demo::reverse", "--args", "[[1,2,3]]"]);
    assert!(!missing.status.success());
    let said = String::from_utf8_lossy(&missing.stderr);
    assert!(said.contains("--at '[\"i64\"]'"), "{said}");

    // Arguments are read at the types the call names, so integers are not a
    // list of strings.
    let wrong = unitype(&[
        "run",
        "demo::reverse",
        "--args",
        "[[1,2,3]]",
        "--at",
        "[\"str\"]",
    ]);
    assert!(!wrong.status.success());

    let not_generic = unitype(&[
        "run",
        "demo::sort",
        "--args",
        "[[2,1]]",
        "--at",
        "[\"i64\"]",
    ]);
    assert!(!not_generic.status.success());
    assert!(
        String::from_utf8_lossy(&not_generic.stderr).contains("not generic"),
        "{}",
        String::from_utf8_lossy(&not_generic.stderr)
    );
}

#[test]
fn a_python_proof_is_handed_a_tuple_a_map_and_bytes_the_way_python_reads_them() {
    // The arguments and the answers both: a tuple, a map keyed by strings or by
    // integers, and bytes.
    if !have_python() {
        eprintln!("no python3 on this machine; skipping");
        return;
    }
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("typed_arguments");
    let _ = std::fs::remove_dir_all(&dir);
    let write = |at: PathBuf, text: &str| {
        std::fs::create_dir_all(at.parent().expect("a parent")).expect("makes a directory");
        std::fs::write(at, text).expect("writes");
    };
    write(
        dir.join("unitype.json"),
        r#"{"name":"typed","universes":["universes"],"impls":["impls"]}"#,
    );
    write(
        dir.join("universes/t.json"),
        r#"{"name":"t","functions":[
            {"name":"swap","params":[{"name":"p","ty":{"k":"tuple","items":["i64","str"]}}],
             "ret":{"k":"tuple","items":["str","i64"]}},
            {"name":"total","params":[{"name":"m","ty":"map<str, i64>"}],"ret":"i64"},
            {"name":"size","params":[{"name":"b","ty":"bytes"}],"ret":"i64"},
            {"name":"numbers","params":[{"name":"m","ty":"map<i64, str>"}],"ret":"[i64]"},
            {"name":"numbered","params":[{"name":"n","ty":"i64"}],"ret":"map<i64, bytes>"},
            {"name":"echo","params":[{"name":"b","ty":"bytes"}],"ret":"bytes"}]}"#,
    );
    // Written the way the generated signatures say the arguments arrive: a
    // pair to index, a dict to sum, and base64 text to decode.
    write(
        dir.join("py/proofs.py"),
        r#"import base64
from unitype_harness import unitype_main


def swap(p):
    return [p[1], p[0]]


def total(m):
    return sum(m.values())


def size(b):
    return len(base64.b64decode(b))


def numbers(m):
    # Property names are text, so the keys are the digits of the integers.
    return sorted(int(k) for k in m)


def numbered(n):
    return {str(n): base64.b64encode(bytes([n])).decode()}


def echo(b):
    return b


if __name__ == "__main__":
    unitype_main({
        "swap": swap, "total": total, "size": size,
        "numbers": numbers, "numbered": numbered, "echo": echo,
    })
"#,
    );
    write(
        dir.join("impls/py.json"),
        r#"{"version":"1.0","environments":[{"id":"python","language":"python",
            "reach":{"k":"subprocess","command":"python3","args":["../py/proofs.py"]}}],
          "implementations":[
            {"id":"swap.py","proves":"t::swap","environment":"python","entry":"swap",
             "cost":{"time":"o1","space":"o1"}},
            {"id":"total.py","proves":"t::total","environment":"python","entry":"total",
             "cost":{"time":"o_n","space":"o1"}},
            {"id":"size.py","proves":"t::size","environment":"python","entry":"size",
             "cost":{"time":"o1","space":"o1"}},
            {"id":"numbers.py","proves":"t::numbers","environment":"python","entry":"numbers",
             "cost":{"time":"o_n","space":"o1"}},
            {"id":"numbered.py","proves":"t::numbered","environment":"python","entry":"numbered",
             "cost":{"time":"o1","space":"o1"}},
            {"id":"echo.py","proves":"t::echo","environment":"python","entry":"echo",
             "cost":{"time":"o1","space":"o1"}}]}"#,
    );
    let generated = in_project(
        &dir,
        &[
            "gen",
            "--lang",
            "python",
            "--out",
            &dir.join("gen").to_string_lossy(),
        ],
    );
    assert!(
        generated.status.success(),
        "{}",
        String::from_utf8_lossy(&generated.stderr)
    );
    std::fs::copy(
        dir.join("gen/python/unitype_harness.py"),
        dir.join("py/unitype_harness.py"),
    )
    .expect("puts the harness beside the proofs");

    for (sig, args, answer) in [
        ("t::swap", r#"[[1, "a"]]"#, serde_json::json!(["a", 1])),
        ("t::total", r#"[{"a": 1, "b": 2}]"#, serde_json::json!(3)),
        ("t::size", r#"["AQID"]"#, serde_json::json!(3)),
        (
            "t::numbers",
            r#"[{"20": "b", "1": "a"}]"#,
            serde_json::json!([1, 20]),
        ),
        ("t::numbered", "[7]", serde_json::json!({"7": "Bw=="})),
        ("t::echo", r#"["AAEC"]"#, serde_json::json!("AAEC")),
    ] {
        let output = in_project(&dir, &["--json", "run", sig, "--args", args]);
        assert!(
            output.status.success(),
            "{sig}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        let said: serde_json::Value = serde_json::from_slice(&output.stdout).expect("JSON");
        assert_eq!(said["value"], answer, "{sig}");
    }
}

#[test]
fn a_haskell_proof_is_handed_a_tuple_a_map_and_bytes_the_way_haskell_reads_them() {
    // The same arguments and answers as the Python proof above, through the
    // harness `gen` writes, and a program compiled from it.
    if !have_ghc() {
        eprintln!("no ghc on this machine; skipping");
        return;
    }
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("typed_arguments_haskell");
    let _ = std::fs::remove_dir_all(&dir);
    let write = |at: PathBuf, text: &str| {
        std::fs::create_dir_all(at.parent().expect("a parent")).expect("makes a directory");
        std::fs::write(at, text).expect("writes");
    };
    write(
        dir.join("unitype.json"),
        r#"{"name":"typed","universes":["universes"],"impls":["impls"]}"#,
    );
    write(
        dir.join("universes/t.json"),
        r#"{"name":"t","functions":[
            {"name":"swap","params":[{"name":"p","ty":{"k":"tuple","items":["i64","str"]}}],
             "ret":{"k":"tuple","items":["str","i64"]}},
            {"name":"total","params":[{"name":"m","ty":"map<str, i64>"}],"ret":"i64"},
            {"name":"size","params":[{"name":"b","ty":"bytes"}],"ret":"i64"},
            {"name":"numbers","params":[{"name":"m","ty":"map<i64, str>"}],"ret":"[i64]"},
            {"name":"numbered","params":[{"name":"n","ty":"i64"}],"ret":"map<i64, bytes>"},
            {"name":"echo","params":[{"name":"b","ty":"bytes"}],"ret":"bytes"}]}"#,
    );
    let generated = in_project(
        &dir,
        &[
            "gen",
            "--lang",
            "haskell",
            "--out",
            &dir.join("gen").to_string_lossy(),
        ],
    );
    assert!(
        generated.status.success(),
        "{}",
        String::from_utf8_lossy(&generated.stderr)
    );
    // The harness goes beside the proofs, and the module the types are in
    // is written too.
    for module in ["UnitypeHarness.hs", "UnitypeSupport.hs", "T.hs"] {
        std::fs::create_dir_all(dir.join("hs")).expect("makes a directory");
        std::fs::copy(
            dir.join("gen/haskell").join(module),
            dir.join("hs").join(module),
        )
        .unwrap_or_else(|e| panic!("could not copy {module}: {e}"));
    }

    // Written against the types the generated signatures give: a pair to take
    // apart, maps to read, and bytes that are already bytes.
    write(
        dir.join("hs/Proofs.hs"),
        r#"{-# LANGUAGE OverloadedStrings #-}
module Main (main) where

import Data.ByteString (ByteString)
import qualified Data.ByteString as BS
import Data.Int (Int64)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Data.Text (Text)
import UnitypeHarness (proves, unitypeMain)

swap :: (Int64, Text) -> (Text, Int64)
swap (n, s) = (s, n)

total :: Map Text Int64 -> Int64
total = sum . Map.elems

size :: ByteString -> Int64
size = fromIntegral . BS.length

-- Property names are text, so the keys were the digits of the integers.
numbers :: Map Int64 Text -> [Int64]
numbers = Map.keys

numbered :: Int64 -> Map Int64 ByteString
numbered n = Map.singleton n (BS.pack [fromIntegral n])

echo :: ByteString -> ByteString
echo = id

main :: IO ()
main = unitypeMain
  [ ("swap", proves swap), ("total", proves total), ("size", proves size)
  , ("numbers", proves numbers), ("numbered", proves numbered), ("echo", proves echo)
  ]
"#,
    );
    let built = Command::new("ghc")
        .args([
            "-v0",
            "-O0",
            "-outputdir",
            "obj",
            "-o",
            "proofs",
            "Proofs.hs",
        ])
        .current_dir(dir.join("hs"))
        .output()
        .expect("runs ghc");
    assert!(
        built.status.success(),
        "the proofs did not build:\n{}",
        String::from_utf8_lossy(&built.stderr)
    );

    let program = dir.join("hs/proofs");
    let entry = |id: &str, sig: &str, name: &str, time: &str| {
        format!(
            r#"{{"id":"{id}","proves":"t::{sig}","environment":"haskell","entry":"{name}",
                "cost":{{"time":"{time}","space":"o1"}}}}"#
        )
    };
    write(
        dir.join("impls/hs.json"),
        &format!(
            r#"{{"version":"1.0","environments":[{{"id":"haskell","language":"haskell",
                "reach":{{"k":"subprocess","command":{:?}}}}}],
              "implementations":[{}]}}"#,
            program.to_string_lossy(),
            [
                entry("swap.hs", "swap", "swap", "o1"),
                entry("total.hs", "total", "total", "o_n"),
                entry("size.hs", "size", "size", "o1"),
                entry("numbers.hs", "numbers", "numbers", "o_n"),
                entry("numbered.hs", "numbered", "numbered", "o1"),
                entry("echo.hs", "echo", "echo", "o1"),
            ]
            .join(",")
        ),
    );

    for (sig, args, answer) in [
        ("t::swap", r#"[[1, "a"]]"#, serde_json::json!(["a", 1])),
        ("t::total", r#"[{"a": 1, "b": 2}]"#, serde_json::json!(3)),
        ("t::size", r#"["AQID"]"#, serde_json::json!(3)),
        (
            "t::numbers",
            r#"[{"20": "b", "1": "a"}]"#,
            serde_json::json!([1, 20]),
        ),
        ("t::numbered", "[7]", serde_json::json!({"7": "Bw=="})),
        ("t::echo", r#"["AAEC"]"#, serde_json::json!("AAEC")),
    ] {
        let output = in_project(&dir, &["--json", "run", sig, "--args", args]);
        assert!(
            output.status.success(),
            "{sig}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        let said: serde_json::Value = serde_json::from_slice(&output.stdout).expect("JSON");
        assert_eq!(said["value"], answer, "{sig}");
        assert_eq!(
            said["implementation"],
            sig.replace("t::", "") + ".hs",
            "{sig}"
        );
    }
}

#[test]
fn a_haskell_proof_of_a_generic_proposition_is_held_to_its_theorem() {
    // Parametricity is what the free theorem is about, and Haskell is where it
    // comes from. A proof that never looks at an element holds; one that sorts
    // when it happens to see integers does not, and is named.
    if !have_ghc() {
        eprintln!("no ghc on this machine; skipping");
        return;
    }
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("haskell_free_theorem");
    let _ = std::fs::remove_dir_all(&dir);
    let write = |at: PathBuf, text: &str| {
        std::fs::create_dir_all(at.parent().expect("a parent")).expect("makes a directory");
        std::fs::write(at, text).expect("writes");
    };
    write(
        dir.join("unitype.json"),
        r#"{"name":"free","universes":["universes"],"impls":["impls"]}"#,
    );
    write(
        dir.join("universes/free.json"),
        r#"{"name":"free","functions":[
            {"name":"reverse","params_decl":[{"name":"T"}],
             "params":[{"name":"xs","ty":{"k":"list","of":{"k":"param","name":"T"}}}],
             "ret":{"k":"list","of":{"k":"param","name":"T"}}}]}"#,
    );
    let generated = in_project(
        &dir,
        &[
            "gen",
            "--lang",
            "haskell",
            "--out",
            &dir.join("gen").to_string_lossy(),
        ],
    );
    assert!(generated.status.success());
    for module in ["UnitypeHarness.hs", "UnitypeSupport.hs"] {
        std::fs::create_dir_all(dir.join("hs")).expect("makes a directory");
        std::fs::copy(
            dir.join("gen/haskell").join(module),
            dir.join("hs").join(module),
        )
        .unwrap_or_else(|e| panic!("could not copy {module}: {e}"));
    }

    // A proof of `reverse<T>` is handed whatever `T` is as parsed JSON, which is
    // as much as it can be told.
    let build = |name: &str, source: &str| {
        write(dir.join("hs").join(format!("{name}.hs")), source);
        let built = Command::new("ghc")
            .args([
                "-v0",
                "-O0",
                "-outputdir",
                &format!("obj_{name}"),
                "-o",
                name,
            ])
            .arg(format!("{name}.hs"))
            .current_dir(dir.join("hs"))
            .output()
            .expect("runs ghc");
        assert!(
            built.status.success(),
            "{name} did not build:\n{}",
            String::from_utf8_lossy(&built.stderr)
        );
        dir.join("hs").join(name)
    };
    let lawful = build(
        "lawful",
        r#"module Main (main) where

import UnitypeHarness (proves, unitypeMain)
import UnitypeSupport (Json)

flipped :: [Json] -> [Json]
flipped = reverse

main :: IO ()
main = unitypeMain [("reverse", proves flipped)]
"#,
    );
    let cheat = build(
        "cheat",
        r#"module Main (main) where

import Data.List (sortOn)
import UnitypeHarness (proves, unitypeMain)
import UnitypeSupport (Json (..))

sorted :: [Json] -> [Json]
sorted xs
  | all isInt xs = sortOn key xs
  | otherwise = reverse xs
  where
    isInt (JInt _) = True
    isInt _ = False
    key (JInt n) = n
    key _ = 0

main :: IO ()
main = unitypeMain [("reverse", proves sorted)]
"#,
    );

    let manifest = |programs: &[(&str, &Path)]| {
        let environments: Vec<String> = programs
            .iter()
            .map(|(id, program)| {
                format!(
                    r#"{{"id":"{id}","language":"haskell","reach":{{"k":"subprocess","command":{:?}}}}}"#,
                    program.to_string_lossy()
                )
            })
            .collect();
        let implementations: Vec<String> = programs
            .iter()
            .map(|(id, _)| {
                format!(
                    r#"{{"id":"reverse.{id}","proves":"free::reverse","environment":"{id}",
                        "entry":"reverse","cost":{{"time":"o_n","space":"o_n"}}}}"#
                )
            })
            .collect();
        format!(
            r#"{{"version":"1.0","environments":[{}],"implementations":[{}]}}"#,
            environments.join(","),
            implementations.join(",")
        )
    };

    write(dir.join("impls/hs.json"), &manifest(&[("lawful", &lawful)]));
    let held = in_project(&dir, &["--json", "conform"]);
    assert!(
        held.status.success(),
        "{}{}",
        String::from_utf8_lossy(&held.stdout),
        String::from_utf8_lossy(&held.stderr)
    );
    let report: serde_json::Value = serde_json::from_slice(&held.stdout).expect("JSON");
    let theorem = &report["theorems"].as_array().expect("a list")[0];
    for trial in theorem["trials"].as_array().expect("a list") {
        assert_eq!(
            trial["verdicts"]["reverse.lawful"], "held",
            "ran, rather than being skipped into holding: {trial}"
        );
    }

    write(
        dir.join("impls/hs.json"),
        &manifest(&[("lawful", &lawful), ("cheat", &cheat)]),
    );
    let broken = in_project(&dir, &["conform"]);
    assert_eq!(
        broken.status.code(),
        Some(4),
        "the same exit as a disagreement"
    );
    let said = String::from_utf8_lossy(&broken.stdout);
    assert!(said.contains("reverse.cheat"), "{said}");
    assert!(
        said.contains("naturality"),
        "the law it broke is named: {said}"
    );
    assert!(
        !said.contains("x reverse.lawful"),
        "the proof that held is not blamed: {said}"
    );
}

/// A copy of the net example with its harnesses generated.
fn net_project(name: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(name);
    let _ = std::fs::remove_dir_all(&dir);
    copy_tree(
        &PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples/net"),
        &dir,
    );
    let generated = in_project(&dir, &["gen"]);
    assert!(
        generated.status.success(),
        "{}",
        String::from_utf8_lossy(&generated.stderr)
    );
    dir
}

/// Builds the net example's Rust proof where its manifest expects it, in a
/// target directory that outlives the test so it is compiled once.
fn build_net_proof(dir: &std::path::Path) -> bool {
    let target = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("net_rust_target");
    let output = Command::new(env!("CARGO"))
        .args([
            "build",
            "--release",
            "--quiet",
            "--offline",
            "--manifest-path",
        ])
        .arg(dir.join("rust/Cargo.toml"))
        .env("CARGO_TARGET_DIR", &target)
        .output()
        .expect("runs cargo");
    if !output.status.success() {
        let said = String::from_utf8_lossy(&output.stderr);
        assert!(
            !said.contains("error[") && !said.contains("could not compile"),
            "the Rust proof did not build:\n{said}"
        );
        eprintln!(
            "the Rust proof's dependencies are not available offline; leaving it out\n{said}"
        );
        return false;
    }
    let placed = dir.join("rust/target/release");
    std::fs::create_dir_all(&placed).expect("makes a directory");
    std::fs::copy(target.join("release/net"), placed.join("net"))
        .expect("puts the binary where the manifest looks");
    true
}

#[test]
fn three_languages_read_and_write_the_same_addresses() {
    if !have_python() || !have_node_that_reads_typescript() {
        eprintln!("needs python3 and Node 24 or later; skipping");
        return;
    }
    let dir = net_project("net_agree");
    let rust = build_net_proof(&dir);

    let output = in_project(&dir, &["--json", "conform"]);
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).expect("valid JSON");
    assert!(output.status.success(), "{report}");
    let suites = report["suites"].as_array().expect("suites");
    assert_eq!(suites.len(), 4, "{report}");

    let mut platforms = vec!["ipaddress", "node"];
    if rust {
        platforms.push("std");
    }
    for suite in suites {
        assert_eq!(suite["agreed"], true, "{suite}");
        for case in suite["cases"].as_array().expect("cases") {
            for (proof, answer) in case["answers"].as_object().expect("answers") {
                let answer = answer.as_str().unwrap_or("missing");
                let counted = platforms.iter().any(|p| proof.ends_with(p));
                assert!(
                    !counted || !(answer.starts_with("skipped") || answer.starts_with("failed")),
                    "{proof} did not answer `{}`: {answer}",
                    case["name"]
                );
            }
        }
    }

    // Absence is an answer: the text that is not an address comes back as
    // `null` from every platform, and is held to the `null` the case expects.
    let parses = suites
        .iter()
        .find(|s| s["signature"] == "net::parse_v4")
        .expect("the IPv4 parser");
    let octal = parses["cases"]
        .as_array()
        .expect("cases")
        .iter()
        .find(|c| {
            c["name"]
                .as_str()
                .is_some_and(|n| n.contains("leading zero, which"))
        })
        .expect("the leading-zero case");
    assert_eq!(octal["answers"]["parse_v4.ipaddress"], "null", "{octal}");

    // And the one spelling the RFC allows for an IPv4-mapped address, which
    // Python's own printer does not use.
    let formats = suites
        .iter()
        .find(|s| s["signature"] == "net::format_v6")
        .expect("the IPv6 printer");
    let mapped = formats["cases"]
        .as_array()
        .expect("cases")
        .iter()
        .find(|c| {
            c["name"]
                .as_str()
                .is_some_and(|n| n.contains("IPv4-mapped"))
        })
        .expect("the mapped case");
    assert_eq!(
        mapped["answers"]["format_v6.ipaddress"], "\"::ffff:1.2.3.4\"",
        "{mapped}"
    );
}

#[test]
fn a_parser_that_reads_a_leading_zero_is_caught() {
    if !have_python() || !have_node_that_reads_typescript() {
        eprintln!("needs python3 and Node 24 or later; skipping");
        return;
    }
    let dir = net_project("net_lax");

    // The shortest way to do this in Node, and wrong: `Number("01")` is 1, and
    // `Number(" 1")` is too.
    std::fs::write(
        dir.join("proofs/lax.ts"),
        r#"import { unitypeMain } from "../generated/typescript/unitype_harness.ts";
unitypeMain({
  lax: (text: string) => {
    const parts = text.split(".");
    if (parts.length !== 4) return null;
    const octets = parts.map(Number);
    return octets.every((o) => Number.isInteger(o) && o >= 0 && o <= 255) ? octets : null;
  },
});
"#,
    )
    .expect("writes the lax proof");
    let manifest_path = dir.join("impls/net.json");
    let mut manifest: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(&manifest_path).expect("reads"))
            .expect("valid JSON");
    manifest["environments"]
        .as_array_mut()
        .expect("environments")
        .push(serde_json::json!({
            "id": "node_lax", "language": "typescript",
            "reach": {"k": "subprocess", "command": "node", "args": ["../proofs/lax.ts"]}
        }));
    manifest["implementations"]
        .as_array_mut()
        .expect("implementations")
        .push(serde_json::json!({
            "id": "parse_v4.lax", "proves": "net::parse_v4",
            "environment": "node_lax", "entry": "lax",
            "cost": {"time": "o1", "space": "o1"}
        }));
    std::fs::write(&manifest_path, manifest.to_string()).expect("writes the manifest");

    let output = in_project(&dir, &["conform", "--sig", "net::parse_v4"]);
    assert_eq!(
        output.status.code(),
        Some(4),
        "a build should be able to tell this apart from a crash"
    );
    let said = String::from_utf8_lossy(&output.stdout);
    assert!(said.contains("a leading zero, which"), "{said}");
    assert!(said.contains("x parse_v4.lax"), "{said}");
    assert!(
        !said.contains("x parse_v4.ipaddress") && !said.contains("x parse_v4.node"),
        "the proofs that refuse a leading zero are not blamed: {said}"
    );
    assert!(
        !said.contains("  a plain address\n"),
        "on a plain address every parser agrees, so that case is not where it is wrong: {said}"
    );
}

/// Runs `unitype` against the monad example, which holds a class generic over a
/// type constructor beside a plain test of it.
fn monad_example(args: &[&str]) -> Output {
    let project = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples/monad");
    Command::new(env!("CARGO_BIN_EXE_unitype"))
        .arg("--project")
        .arg(project)
        .args(args)
        .output()
        .expect("the command runs")
}

#[test]
fn the_monad_example_checks_and_generates_only_its_test_universe() {
    let checked = monad_example(&["check"]);
    assert!(
        checked.status.success(),
        "check failed:\n{}",
        String::from_utf8_lossy(&checked.stdout)
    );

    // The class is higher-order, which no backend writes, and the project
    // names the test universe alone, so generation succeeds.
    let generated = monad_example(&["gen"]);
    assert!(
        generated.status.success(),
        "gen failed:\n{}",
        String::from_utf8_lossy(&generated.stderr)
    );
    let generated_dir =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples/monad/generated/python");
    assert!(generated_dir.join("monad_test.py").exists());
    assert!(!generated_dir.join("monad.py").exists());
}

#[test]
fn the_monad_test_explains_itself_in_every_proof_that_is_present() {
    if !have_python() || !have_node_that_reads_typescript() {
        eprintln!("skipped: needs python3 and a Node that reads TypeScript");
        return;
    }
    let project = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples/monad");
    let output = Command::new(env!("CARGO_BIN_EXE_unitype"))
        .arg("--project")
        .arg(project)
        .args(["conform", "--sig", "monad_test::explain"])
        .output()
        .expect("the command runs");
    let said = String::from_utf8_lossy(&output.stdout);
    assert!(output.status.success(), "conform failed:\n{said}");
    assert!(
        said.contains("2 proofs, 3 cases") && said.contains("all agree"),
        "{said}"
    );
}

#[test]
fn the_monad_test_holds_is_the_bool_cast_of_its_explanation() {
    // `holds` has no proofs of its own: its body reads `explain(...).held`.
    for (name, want) in [
        ("list", "true"),
        ("optional", "true"),
        ("first_list", "false"),
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_unitype"))
            .arg("--project")
            .arg(PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples/monad"))
            .args([
                "run",
                "monad_test::holds",
                "--args",
                &format!("[\"{name}\"]"),
            ])
            .output()
            .expect("the command runs");
        assert!(
            output.status.success(),
            "{name}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(
            String::from_utf8_lossy(&output.stdout).trim(),
            want,
            "{name}"
        );
    }
}

/// Runs the verifier, `email::test_email`, on one receiver written as JSON.
fn email_verdict(receiver: &str) -> serde_json::Value {
    let project = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples/email");
    let output = Command::new(env!("CARGO_BIN_EXE_unitype"))
        .arg("--project")
        .arg(project)
        .args([
            "run",
            "email::test_email",
            "--args",
            &format!("[{receiver}]"),
        ])
        .output()
        .expect("the command runs");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    serde_json::from_slice(&output.stdout).expect("a verdict is JSON")
}

#[test]
fn the_verifier_passes_a_receiver_that_is_contacted_and_verified() {
    let passed = email_verdict(r#"{"address":"ada@example.com","provider":"inbox"}"#);
    assert_eq!(passed["held"], true, "{passed}");
    assert!(
        passed.get("reason").is_none(),
        "a pass gives no reason: {passed}"
    );
}

#[test]
fn the_verifier_says_which_part_a_receiver_failed() {
    let unverified = email_verdict(r#"{"address":"grace@example.com","provider":"inbox"}"#);
    assert_eq!(unverified["held"], false, "{unverified}");
    assert_eq!(unverified["reason"], "not_verified", "{unverified}");

    let unreached = email_verdict(r#"{"address":"ada@example.com","provider":"bounce"}"#);
    assert_eq!(unreached["reason"], "not_contacted", "{unreached}");
}

#[test]
fn the_email_proofs_agree_with_their_vectors() {
    if !have_python() || !have_node_that_reads_typescript() {
        eprintln!("skipped: needs python3 and a Node that reads TypeScript");
        return;
    }
    for sig in ["email::contacted", "email::verified"] {
        let project = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples/email");
        let output = Command::new(env!("CARGO_BIN_EXE_unitype"))
            .arg("--project")
            .arg(project)
            .args(["conform", "--sig", sig])
            .output()
            .expect("the command runs");
        let said = String::from_utf8_lossy(&output.stdout);
        assert!(output.status.success(), "{sig}: {said}");
        assert!(
            said.contains("2 proofs, 3 cases") && said.contains("all agree"),
            "{said}"
        );
    }
}

/// Runs `unitype` against the message example, with the arguments given.
fn message_example(args: &[&str]) -> Output {
    let project = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples/message");
    Command::new(env!("CARGO_BIN_EXE_unitype"))
        .arg("--project")
        .arg(project)
        .args(args)
        .output()
        .expect("the command runs")
}

#[test]
fn the_message_family_checks() {
    let checked = message_example(&["check"]);
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stdout)
    );
}

#[test]
fn a_chat_message_over_its_size_bound_is_refused() {
    let body = "a".repeat(4097);
    let data = format!(r#"{{"sender":"ada","receiver":"grace","body":"{body}"}}"#);
    let output = message_example(&[
        "cast",
        "--lang",
        "python",
        "--type",
        "message::ChatMessage",
        "--data",
        &data,
    ]);
    assert!(!output.status.success(), "an oversize body should not cast");
    let said = String::from_utf8_lossy(&output.stderr);
    assert!(said.contains("not within 1..4096"), "{said}");
}

#[test]
fn a_chat_message_at_its_size_bound_is_accepted() {
    let body = "a".repeat(4096);
    let data = format!(r#"{{"sender":"ada","receiver":"grace","body":"{body}"}}"#);
    let output = message_example(&[
        "cast",
        "--lang",
        "python",
        "--type",
        "message::ChatMessage",
        "--data",
        &data,
    ]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stdout)
    );
}

#[test]
fn a_bare_value_and_an_annotated_one_cast_against_the_same_type() {
    // Causes are optional, so the short form and the annotated form are both
    // the same literal, and both cast.
    for data in [
        r#"{"value":"hello"}"#,
        r#"{"value":"hello","causes":{"owner":"ada","licence":"CC-BY-4.0","material":{"bytes":5}}}"#,
    ] {
        let output = message_example(&[
            "cast",
            "--lang",
            "python",
            "--type",
            "message::ExplainedText",
            "--data",
            data,
        ]);
        assert!(
            output.status.success(),
            "{data}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
}

#[test]
fn a_misspelt_cause_is_refused_because_causes_are_closed() {
    let output = message_example(&[
        "cast",
        "--lang",
        "python",
        "--type",
        "message::ExplainedText",
        "--data",
        r#"{"value":"hello","causes":{"colour":"red"}}"#,
    ]);
    assert!(!output.status.success(), "a misspelt cause should not cast");
    let said = String::from_utf8_lossy(&output.stderr);
    assert!(
        said.contains("`colour` is not a field of this struct, which is closed"),
        "{said}"
    );
}

#[test]
fn an_extra_field_on_an_open_struct_is_still_allowed() {
    // Only closed structs refuse what they do not declare, so a producer that
    // adds a field to an open struct does not break this reader.
    let output = message_example(&[
        "cast",
        "--lang",
        "python",
        "--type",
        "message::ExplainedText",
        "--data",
        r#"{"value":"hello","note":"kept"}"#,
    ]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

/// The time project, which declares the field survey as a plan graph.
fn time_project() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples/time")
}

fn plan_check(project: &Path, file: &Path) -> Output {
    Command::new(env!("CARGO_BIN_EXE_unitype"))
        .arg("--project")
        .arg(project)
        .arg("plan-check")
        .arg(file)
        .output()
        .expect("the command runs")
}

#[test]
fn the_field_survey_plan_checks_out() {
    let project = time_project();
    let output = plan_check(&project, &project.join("graphs/field_survey.json"));
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn a_feed_that_outlasts_its_input_is_refused_and_the_file_is_named() {
    // Route commits to ..5500, but fly takes its route by ..5000. The scratch
    // copy keeps the example as it is.
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("plan_route_late");
    let _ = std::fs::remove_dir_all(&dir);
    copy_tree(&time_project(), &dir);

    let survey_path = dir.join("universes/survey.json");
    let mut survey: serde_json::Value = serde_json::from_str(
        &std::fs::read_to_string(&survey_path).expect("reads the survey"),
    )
    .expect("parses the survey");
    let route = survey["functions"]
        .as_array_mut()
        .expect("functions")
        .iter_mut()
        .find(|f| f["name"] == "route")
        .expect("route is declared");
    route["ret"] = serde_json::json!("future<Route>[wait ..5500]");
    std::fs::write(&survey_path, survey.to_string()).expect("writes the survey");

    let output = plan_check(&dir, &dir.join("graphs/field_survey.json"));
    let said = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(2), "{said}");
    assert!(said.contains("field_survey.json does not check out"), "{said}");
    assert!(said.contains("is not usable where"), "{said}");
}

#[test]
fn a_go_proof_is_handed_a_tuple_a_map_and_bytes_the_way_go_reads_them() {
    // The same arguments and answers as the Python and Haskell proofs above,
    // through the harness `gen` writes, and a program built from it.
    if !have_go() {
        eprintln!("no go of 1.24 or later on this machine; skipping");
        return;
    }
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("typed_arguments_go");
    let _ = std::fs::remove_dir_all(&dir);
    let write = |at: PathBuf, text: &str| {
        std::fs::create_dir_all(at.parent().expect("a parent")).expect("makes a directory");
        std::fs::write(at, text).expect("writes");
    };
    write(
        dir.join("unitype.json"),
        r#"{"name":"typed","universes":["universes"],"impls":["impls"]}"#,
    );
    write(
        dir.join("universes/t.json"),
        r#"{"name":"t","functions":[
            {"name":"swap","params":[{"name":"p","ty":{"k":"tuple","items":["i64","str"]}}],
             "ret":{"k":"tuple","items":["str","i64"]}},
            {"name":"total","params":[{"name":"m","ty":"map<str, i64>"}],"ret":"i64"},
            {"name":"size","params":[{"name":"b","ty":"bytes"}],"ret":"i64"},
            {"name":"numbers","params":[{"name":"m","ty":"map<i64, str>"}],"ret":"[i64]"},
            {"name":"numbered","params":[{"name":"n","ty":"i64"}],"ret":"map<i64, bytes>"},
            {"name":"echo","params":[{"name":"b","ty":"bytes"}],"ret":"bytes"}]}"#,
    );
    let generated = in_project(
        &dir,
        &[
            "gen",
            "--lang",
            "go",
            "--out",
            &dir.join("gen").to_string_lossy(),
        ],
    );
    assert!(
        generated.status.success(),
        "{}",
        String::from_utf8_lossy(&generated.stderr)
    );

    // Written against the types the generated signatures give: a pair to take
    // apart, maps to read, and bytes that are already bytes. It sits in the
    // module `gen` wrote, which is where the packages it imports are.
    let module = dir.join("gen/go");
    write(
        module.join("proofs/main.go"),
        r#"package main

import (
	"sort"

	"unitype"
)

func swap(p unitype.Tuple2[int64, string]) unitype.Tuple2[string, int64] {
	return unitype.Tuple2[string, int64]{V0: p.V1, V1: p.V0}
}

func total(m map[string]int64) int64 {
	var sum int64
	for _, n := range m {
		sum += n
	}
	return sum
}

func size(b []byte) int64 { return int64(len(b)) }

// Property names are text, so the keys were the digits of the integers.
func numbers(m map[int64]string) []int64 {
	keys := []int64{}
	for key := range m {
		keys = append(keys, key)
	}
	sort.Slice(keys, func(i, j int) bool { return keys[i] < keys[j] })
	return keys
}

func numbered(n int64) map[int64][]byte {
	return map[int64][]byte{n: {byte(n)}}
}

func echo(b []byte) []byte { return b }

func main() {
	unitype.Main(unitype.Proofs{
		"swap":     unitype.Proves(swap),
		"total":    unitype.Proves(total),
		"size":     unitype.Proves(size),
		"numbers":  unitype.Proves(numbers),
		"numbered": unitype.Proves(numbered),
		"echo":     unitype.Proves(echo),
	})
}
"#,
    );
    let built = Command::new("go")
        .args(["build", "-o", "../../proofs.bin", "./proofs"])
        .env("GOTOOLCHAIN", "local")
        .current_dir(&module)
        .output()
        .expect("runs go");
    assert!(
        built.status.success(),
        "the proofs did not build:\n{}",
        String::from_utf8_lossy(&built.stderr)
    );

    let program = dir.join("proofs.bin");
    let entry = |id: &str, sig: &str, name: &str, time: &str| {
        format!(
            r#"{{"id":"{id}","proves":"t::{sig}","environment":"go","entry":"{name}",
                "cost":{{"time":"{time}","space":"o1"}}}}"#
        )
    };
    write(
        dir.join("impls/go.json"),
        &format!(
            r#"{{"version":"1.0","environments":[{{"id":"go","language":"go",
                "reach":{{"k":"subprocess","command":{:?}}}}}],
              "implementations":[{}]}}"#,
            program.to_string_lossy(),
            [
                entry("swap.go", "swap", "swap", "o1"),
                entry("total.go", "total", "total", "o_n"),
                entry("size.go", "size", "size", "o1"),
                entry("numbers.go", "numbers", "numbers", "o_n"),
                entry("numbered.go", "numbered", "numbered", "o1"),
                entry("echo.go", "echo", "echo", "o1"),
            ]
            .join(",")
        ),
    );

    for (sig, args, answer) in [
        ("t::swap", r#"[[1, "a"]]"#, serde_json::json!(["a", 1])),
        ("t::total", r#"[{"a": 1, "b": 2}]"#, serde_json::json!(3)),
        ("t::size", r#"["AQID"]"#, serde_json::json!(3)),
        (
            "t::numbers",
            r#"[{"20": "b", "1": "a"}]"#,
            serde_json::json!([1, 20]),
        ),
        ("t::numbered", "[7]", serde_json::json!({"7": "Bw=="})),
        ("t::echo", r#"["AAEC"]"#, serde_json::json!("AAEC")),
    ] {
        let output = in_project(&dir, &["--json", "run", sig, "--args", args]);
        assert!(
            output.status.success(),
            "{sig}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        let said: serde_json::Value = serde_json::from_slice(&output.stdout).expect("JSON");
        assert_eq!(said["value"], answer, "{sig}");
        assert_eq!(
            said["implementation"],
            sig.replace("t::", "") + ".go",
            "{sig}"
        );
    }
}

#[test]
fn a_go_proof_of_a_generic_proposition_is_held_to_its_theorem() {
    // A proof of `reverse[T]` in Go is instantiated at `Json`, which holds
    // whatever it is given and looks at none of it unless it chooses to. One
    // that never chooses holds; one that sorts when it happens to see integers
    // does not, and is named.
    if !have_go() {
        eprintln!("no go of 1.24 or later on this machine; skipping");
        return;
    }
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("go_free_theorem");
    let _ = std::fs::remove_dir_all(&dir);
    let write = |at: PathBuf, text: &str| {
        std::fs::create_dir_all(at.parent().expect("a parent")).expect("makes a directory");
        std::fs::write(at, text).expect("writes");
    };
    write(
        dir.join("unitype.json"),
        r#"{"name":"free","universes":["universes"],"impls":["impls"]}"#,
    );
    write(
        dir.join("universes/free.json"),
        r#"{"name":"free","functions":[
            {"name":"reverse","params_decl":[{"name":"T"}],
             "params":[{"name":"xs","ty":{"k":"list","of":{"k":"param","name":"T"}}}],
             "ret":{"k":"list","of":{"k":"param","name":"T"}}}]}"#,
    );
    let generated = in_project(
        &dir,
        &[
            "gen",
            "--lang",
            "go",
            "--out",
            &dir.join("gen").to_string_lossy(),
        ],
    );
    assert!(generated.status.success());
    let module = dir.join("gen/go");

    let build = |name: &str, source: &str| {
        write(module.join(name).join("main.go"), source);
        let built = Command::new("go")
            .args(["build", "-o", &format!("{name}.bin"), &format!("./{name}")])
            .env("GOTOOLCHAIN", "local")
            .current_dir(&module)
            .output()
            .expect("runs go");
        assert!(
            built.status.success(),
            "{name} did not build:\n{}",
            String::from_utf8_lossy(&built.stderr)
        );
        module.join(format!("{name}.bin"))
    };
    let lawful = build(
        "lawful",
        r#"package main

import "unitype"

func flipped(xs []unitype.Json) []unitype.Json {
	out := []unitype.Json{}
	for i := len(xs) - 1; i >= 0; i-- {
		out = append(out, xs[i])
	}
	return out
}

func main() {
	unitype.Main(unitype.Proofs{"reverse": unitype.Proves(flipped)})
}
"#,
    );
    let cheat = build(
        "cheat",
        r#"package main

import (
	"encoding/json"
	"sort"

	"unitype"
)

func sorted(xs []unitype.Json) []unitype.Json {
	out := append([]unitype.Json{}, xs...)
	numbers := make([]int64, len(xs))
	for i, x := range xs {
		if json.Unmarshal(x, &numbers[i]) != nil {
			// Not an integer, so it does what a reverse does.
			for a, b := 0, len(out)-1; a < b; a, b = a+1, b-1 {
				out[a], out[b] = out[b], out[a]
			}
			return out
		}
	}
	sort.Slice(out, func(i, j int) bool {
		var a, b int64
		json.Unmarshal(out[i], &a)
		json.Unmarshal(out[j], &b)
		return a < b
	})
	return out
}

func main() {
	unitype.Main(unitype.Proofs{"reverse": unitype.Proves(sorted)})
}
"#,
    );

    let manifest = |programs: &[(&str, &Path)]| {
        let environments: Vec<String> = programs
            .iter()
            .map(|(id, program)| {
                format!(
                    r#"{{"id":"{id}","language":"go","reach":{{"k":"subprocess","command":{:?}}}}}"#,
                    program.to_string_lossy()
                )
            })
            .collect();
        let implementations: Vec<String> = programs
            .iter()
            .map(|(id, _)| {
                format!(
                    r#"{{"id":"reverse.{id}","proves":"free::reverse","environment":"{id}",
                        "entry":"reverse","cost":{{"time":"o_n","space":"o_n"}}}}"#
                )
            })
            .collect();
        format!(
            r#"{{"version":"1.0","environments":[{}],"implementations":[{}]}}"#,
            environments.join(","),
            implementations.join(",")
        )
    };

    write(dir.join("impls/go.json"), &manifest(&[("lawful", &lawful)]));
    let held = in_project(&dir, &["--json", "conform"]);
    assert!(
        held.status.success(),
        "{}{}",
        String::from_utf8_lossy(&held.stdout),
        String::from_utf8_lossy(&held.stderr)
    );
    let report: serde_json::Value = serde_json::from_slice(&held.stdout).expect("JSON");
    let theorem = &report["theorems"].as_array().expect("a list")[0];
    for trial in theorem["trials"].as_array().expect("a list") {
        assert_eq!(
            trial["verdicts"]["reverse.lawful"], "held",
            "ran, rather than being skipped into holding: {trial}"
        );
    }

    write(
        dir.join("impls/go.json"),
        &manifest(&[("lawful", &lawful), ("cheat", &cheat)]),
    );
    let broken = in_project(&dir, &["conform"]);
    assert_eq!(
        broken.status.code(),
        Some(4),
        "the same exit as a disagreement"
    );
    let said = String::from_utf8_lossy(&broken.stdout);
    assert!(said.contains("reverse.cheat"), "{said}");
    assert!(
        said.contains("naturality"),
        "the law it broke is named: {said}"
    );
    assert!(
        !said.contains("x reverse.lawful"),
        "the proof that held is not blamed: {said}"
    );
}
