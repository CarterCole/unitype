//! Generate, register, dispatch — with nothing written by hand in between.
//!
//! The claim that generated code is *reachable* is easy to make and easy to
//! leave untested, because the pieces sit in different crates and each one
//! passes its own tests. So this walks the whole path: ask unitype for a
//! harness, write a proof module that uses it, point a manifest at that module,
//! and call the proposition through the dispatcher.
//!
//! If a backend ever emits a harness that does not speak the protocol, this is
//! where it shows up rather than in somebody's project.

use std::path::{Path, PathBuf};
use std::sync::Arc;

use unitype_codegen::{Backend, GenOptions, go, haskell, python, typescript};
use unitype_core::check::{CheckedWorkspace, check_workspace};
use unitype_core::value::Value;
use unitype_core::{BigO, ImplProfile, QualifiedName, Workspace};
use unitype_runtime::environment::Reach;
use unitype_runtime::implementation::Implementation;
use unitype_runtime::{Dispatcher, Environment, Policy, Registry};

const WS: &str = r#"{"universes":[{"name":"demo","types":[
    {"k":"struct","name":"Tally","fields":[
        {"name":"total","ty":"i64"},{"name":"seen","ty":"[str]"}]}],
  "functions":[
    {"name":"tally","params":[{"name":"words","ty":"[str]"}],"ret":"Tally"}]}]}"#;

fn workspace() -> CheckedWorkspace {
    check_workspace(Workspace::from_json(WS).expect("reads")).expect("checks")
}

fn have_python() -> bool {
    std::process::Command::new("python3")
        .arg("--version")
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .status()
        .is_ok_and(|s| s.success())
}

/// Writes the generated Python out, plus a module that uses its harness.
fn generated_module(name: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(name);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("makes a directory");

    for file in python::Python
        .generate(&workspace(), &GenOptions::default())
        .expect("generates")
    {
        let at = dir.join(file.path.file_name().expect("a file name"));
        std::fs::write(at, file.contents).expect("writes");
    }

    // The only thing written by hand: the proof itself, and the line saying
    // which proposition it proves.
    std::fs::write(
        dir.join("proof.py"),
        r#"from unitype_harness import unitype_main
from demo import Tally
import dataclasses


def tally(words):
    counted = Tally(total=len(words), seen=sorted(set(words)))
    return dataclasses.asdict(counted)


if __name__ == "__main__":
    unitype_main({"tally": tally})
"#,
    )
    .expect("writes the proof");
    dir
}

/// Whether this Node runs TypeScript as it is, by dropping the types.
fn have_node() -> bool {
    let Ok(output) = std::process::Command::new("node").arg("--version").output() else {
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

/// Writes the generated TypeScript out, plus a module that uses its harness.
fn generated_node_module(name: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(name);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("makes a directory");

    for file in typescript::TypeScript
        .generate(&workspace(), &GenOptions::default())
        .expect("generates")
    {
        let at = dir.join(file.path.file_name().expect("a file name"));
        std::fs::write(at, file.contents).expect("writes");
    }

    // Says the directory holds modules, so Node does not have to work it out.
    std::fs::write(dir.join("package.json"), "{\"type\": \"module\"}\n").expect("writes");

    // Again the only thing written by hand, and written against the generated
    // `Tally` so that the declaration is loaded rather than merely present.
    std::fs::write(
        dir.join("proof.ts"),
        r#"import { unitypeMain } from "./unitype_harness.ts";
import type { Tally } from "./demo.ts";

function tally(words: string[]): Tally {
  return { total: words.length, seen: [...new Set(words)].sort() };
}

unitypeMain({ tally });
"#,
    )
    .expect("writes the proof");
    dir
}

/// A dispatcher pointed at the Python module, kept alive or not.
fn dispatcher(dir: &Path, persistent: bool) -> Dispatcher {
    dispatcher_for(
        Environment::subprocess("py", "python", "python3", &["proof.py"]),
        dir,
        persistent,
    )
}

/// A dispatcher pointed at the Node module, kept alive or not.
fn node_dispatcher(dir: &Path, persistent: bool) -> Dispatcher {
    dispatcher_for(
        Environment::subprocess("node", "typescript", "node", &["proof.ts"]),
        dir,
        persistent,
    )
}

fn dispatcher_for(mut environment: Environment, dir: &Path, persistent: bool) -> Dispatcher {
    let reached = environment.id.clone();
    if let Reach::Subprocess {
        cwd,
        persistent: keep,
        timeout_ms,
        ..
    } = &mut environment.reach
    {
        *cwd = Some(dir.to_path_buf());
        *keep = persistent;
        *timeout_ms = 30_000;
    }

    let mut registry = Registry::new();
    registry.add_environment(environment).expect("registers");
    registry
        .register(Implementation::new(
            "tally.py",
            "demo::tally".parse::<QualifiedName>().unwrap(),
            reached,
            "tally",
            ImplProfile::new(BigO::ON, BigO::ON),
        ))
        .expect("registers");

    Dispatcher::new(Arc::new(workspace()), Arc::new(registry))
}

fn words(items: &[&str]) -> Value {
    Value::List(items.iter().map(|w| Value::Str((*w).into())).collect())
}

#[tokio::test]
async fn a_generated_harness_is_reachable_as_a_proof() {
    if !have_python() {
        eprintln!("no python3 on this machine; skipping");
        return;
    }

    let dir = generated_module("generated_oneshot");
    let answer = dispatcher(&dir, false)
        .call(
            &"demo::tally".parse().unwrap(),
            vec![words(&["a", "b", "a"])],
            &Policy::Default,
        )
        .await
        .expect("answers");

    // Checked against the signature on the way back, so this really is a Tally
    // rather than something Tally-shaped.
    assert_eq!(answer.value.get("total"), Some(&Value::Int(3)));
    assert_eq!(
        answer.value.get("seen"),
        Some(&words(&["a", "b"])),
        "{:?}",
        answer.value
    );
}

#[tokio::test]
async fn the_same_generated_harness_serves_a_worker_without_changing() {
    if !have_python() {
        return;
    }

    // Nothing about the module differs. Reading lines was always going to work
    // for one message or many, which is why there is no mode to get wrong.
    let dir = generated_module("generated_worker");
    let dispatcher = dispatcher(&dir, true);

    for (input, total) in [
        (&["a"][..], 1),
        (&["a", "b"][..], 2),
        (&["a", "b", "c"][..], 3),
    ] {
        let answer = dispatcher
            .call(
                &"demo::tally".parse().unwrap(),
                vec![words(input)],
                &Policy::Default,
            )
            .await
            .expect("answers");
        assert_eq!(answer.value.get("total"), Some(&Value::Int(total)));
    }

    assert_eq!(
        dispatcher.workers().running().await,
        1,
        "three calls, one interpreter"
    );
}

#[tokio::test]
async fn a_generated_proof_is_held_to_the_signature_like_any_other() {
    if !have_python() {
        return;
    }

    let dir = generated_module("generated_wrong");
    // Replace the proof with one that returns the wrong shape. The generated
    // dataclass would have stopped this; going around it should not get past
    // the boundary check.
    std::fs::write(
        dir.join("proof.py"),
        r#"from unitype_harness import unitype_main

if __name__ == "__main__":
    unitype_main({"tally": lambda words: {"total": "not a number"}})
"#,
    )
    .expect("writes");

    let failed = dispatcher(&dir, false)
        .call(
            &"demo::tally".parse().unwrap(),
            vec![words(&["a"])],
            &Policy::Default,
        )
        .await;

    assert!(
        failed
            .as_ref()
            .is_err_and(|e| e.to_string().contains("not a")),
        "{failed:?}"
    );
}

#[tokio::test]
async fn the_generated_node_harness_is_reachable_as_a_proof_too() {
    if !have_node() {
        eprintln!("no node that reads TypeScript on this machine; skipping");
        return;
    }

    let dir = generated_node_module("generated_node_oneshot");
    let answer = node_dispatcher(&dir, false)
        .call(
            &"demo::tally".parse().unwrap(),
            vec![words(&["a", "b", "a"])],
            &Policy::Default,
        )
        .await
        .expect("answers");

    assert_eq!(answer.value.get("total"), Some(&Value::Int(3)));
    assert_eq!(
        answer.value.get("seen"),
        Some(&words(&["a", "b"])),
        "{:?}",
        answer.value
    );
}

#[tokio::test]
async fn the_generated_node_harness_serves_a_worker_without_changing() {
    if !have_node() {
        return;
    }

    let dir = generated_node_module("generated_node_worker");
    let dispatcher = node_dispatcher(&dir, true);

    for (input, total) in [(&["a"][..], 1), (&["a", "b"][..], 2)] {
        let answer = dispatcher
            .call(
                &"demo::tally".parse().unwrap(),
                vec![words(input)],
                &Policy::Default,
            )
            .await
            .expect("answers");
        assert_eq!(answer.value.get("total"), Some(&Value::Int(total)));
    }

    assert_eq!(
        dispatcher.workers().running().await,
        1,
        "two calls, one interpreter"
    );
}

fn have_ghc() -> bool {
    std::process::Command::new("ghc")
        .arg("--version")
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .status()
        .is_ok_and(|s| s.success())
}

/// Compiles a Haskell proof that sits beside the generated modules.
///
/// Built once and run as a program, which is how a Haskell proof is meant to
/// be reached: starting `runghc` for every call would read the sources again
/// each time.
fn compile_haskell(dir: &Path) {
    let built = std::process::Command::new("ghc")
        .args(["-v0", "-O0", "-outputdir", "obj", "-o", "proof", "Proof.hs"])
        .current_dir(dir)
        .output()
        .expect("runs ghc");
    assert!(
        built.status.success(),
        "the proof did not build:\n{}",
        String::from_utf8_lossy(&built.stderr)
    );
}

/// Writes the generated Haskell out, plus a program that uses its harness.
fn generated_haskell_module(name: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(name);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("makes a directory");

    for file in haskell::Haskell
        .generate(&workspace(), &GenOptions::default())
        .expect("generates")
    {
        let at = dir.join(file.path.file_name().expect("a file name"));
        std::fs::write(at, file.contents).expect("writes");
    }

    // The only thing written by hand: the proof itself, and the line saying
    // which proposition it proves. Written against the generated `Tally` so
    // that the declaration is loaded rather than merely present.
    std::fs::write(
        dir.join("Proof.hs"),
        r#"{-# LANGUAGE OverloadedStrings #-}
module Main (main) where

import qualified Data.Set as Set
import Data.Text (Text)
import Demo (Tally (..))
import UnitypeHarness (proves, unitypeMain)

tally :: [Text] -> Tally
tally words =
  Tally {tallyTotal = fromIntegral (length words), tallySeen = Set.toList (Set.fromList words)}

main :: IO ()
main = unitypeMain [("tally", proves tally)]
"#,
    )
    .expect("writes the proof");
    compile_haskell(&dir);
    dir
}

/// A dispatcher pointed at the compiled Haskell proof, kept alive or not.
fn haskell_dispatcher(dir: &Path, persistent: bool) -> Dispatcher {
    let program = dir.join("proof");
    dispatcher_for(
        Environment::subprocess("hs", "haskell", program.to_str().expect("a path"), &[]),
        dir,
        persistent,
    )
}

#[tokio::test]
async fn the_generated_haskell_harness_is_reachable_as_a_proof_too() {
    if !have_ghc() {
        eprintln!("no ghc on this machine; skipping");
        return;
    }

    let dir = generated_haskell_module("generated_haskell_oneshot");
    let answer = haskell_dispatcher(&dir, false)
        .call(
            &"demo::tally".parse().unwrap(),
            vec![words(&["a", "b", "a"])],
            &Policy::Default,
        )
        .await
        .expect("answers");

    // Checked against the signature on the way back, so this really is a Tally
    // rather than something Tally-shaped.
    assert_eq!(answer.value.get("total"), Some(&Value::Int(3)));
    assert_eq!(
        answer.value.get("seen"),
        Some(&words(&["a", "b"])),
        "{:?}",
        answer.value
    );
}

#[tokio::test]
async fn the_generated_haskell_harness_serves_a_worker_without_changing() {
    if !have_ghc() {
        return;
    }

    let dir = generated_haskell_module("generated_haskell_worker");
    let dispatcher = haskell_dispatcher(&dir, true);

    for (input, total) in [(&["a"][..], 1), (&["a", "b"][..], 2), (&["é", "é"][..], 2)] {
        let answer = dispatcher
            .call(
                &"demo::tally".parse().unwrap(),
                vec![words(input)],
                &Policy::Default,
            )
            .await
            .expect("answers");
        assert_eq!(answer.value.get("total"), Some(&Value::Int(total)));
    }

    assert_eq!(
        dispatcher.workers().running().await,
        1,
        "three calls, one process"
    );
}

#[tokio::test]
async fn a_haskell_proof_that_throws_is_reported_as_failing_not_as_a_broken_environment() {
    if !have_ghc() {
        return;
    }

    let dir = generated_haskell_module("generated_haskell_throws");
    std::fs::write(
        dir.join("Proof.hs"),
        r#"module Main (main) where

import Data.Text (Text)
import Demo (Tally (..))
import UnitypeHarness (proves, unitypeMain)

tally :: [Text] -> Tally
tally _ = error "the tally went wrong"

main :: IO ()
main = unitypeMain [("tally", proves tally)]
"#,
    )
    .expect("writes");
    compile_haskell(&dir);

    let failed = haskell_dispatcher(&dir, false)
        .call(
            &"demo::tally".parse().unwrap(),
            vec![words(&["a"])],
            &Policy::Default,
        )
        .await;

    assert!(
        failed
            .as_ref()
            .is_err_and(|e| e.to_string().contains("the tally went wrong")),
        "{failed:?}"
    );
}

#[tokio::test]
async fn a_generated_haskell_proof_is_held_to_the_signature_like_any_other() {
    if !have_ghc() {
        return;
    }

    let dir = generated_haskell_module("generated_haskell_wrong");
    // Replace the proof with one that returns the wrong shape. The generated
    // record would have stopped this; going around it by answering with parsed
    // JSON should not get past the boundary check.
    std::fs::write(
        dir.join("Proof.hs"),
        r#"{-# LANGUAGE OverloadedStrings #-}
module Main (main) where

import qualified Data.Map.Strict as Map
import Data.Text (Text)
import UnitypeHarness (proves, unitypeMain)
import UnitypeSupport (Json (..))

wrong :: [Text] -> Json
wrong _ = JObject (Map.fromList [("total", JString "not a number")])

main :: IO ()
main = unitypeMain [("tally", proves wrong)]
"#,
    )
    .expect("writes");
    compile_haskell(&dir);

    let failed = haskell_dispatcher(&dir, false)
        .call(
            &"demo::tally".parse().unwrap(),
            vec![words(&["a"])],
            &Policy::Default,
        )
        .await;

    assert!(
        failed
            .as_ref()
            .is_err_and(|e| e.to_string().contains("not a")),
        "{failed:?}"
    );
}

/// Whether this Go reads the generated module, which asks for 1.24.
fn have_go() -> bool {
    let Ok(output) = std::process::Command::new("go").arg("version").output() else {
        return false;
    };
    String::from_utf8_lossy(&output.stdout)
        .split_whitespace()
        .find_map(|word| word.strip_prefix("go1."))
        .and_then(|rest| rest.split('.').next())
        .and_then(|minor| minor.parse::<u32>().ok())
        .is_some_and(|minor| minor >= 24)
}

/// Builds a Go proof that sits in the generated module.
///
/// Built once and run as a program, which is how a Go proof is meant to be
/// reached: `go run` for every call would look for what changed each time.
fn compile_go(dir: &Path) {
    let built = std::process::Command::new("go")
        .args(["build", "-o", "proof.bin", "./proof"])
        .env("GOTOOLCHAIN", "local")
        .current_dir(dir)
        .output()
        .expect("runs go");
    assert!(
        built.status.success(),
        "the proof did not build:\n{}",
        String::from_utf8_lossy(&built.stderr)
    );
}

/// Writes the generated Go out, plus a program that uses its harness.
fn generated_go_module(name: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(name);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("makes a directory");

    for file in go::Go
        .generate(&workspace(), &GenOptions::default())
        .expect("generates")
    {
        // Go keeps a package to a directory, and the module is `go/`.
        let relative = file.path.strip_prefix("go").expect("under go/");
        let at = dir.join(relative);
        std::fs::create_dir_all(at.parent().expect("a parent")).expect("makes the directory");
        std::fs::write(at, file.contents).expect("writes");
    }

    // The only thing written by hand: the proof itself, and the line saying
    // which proposition it proves. Written against the generated `Tally` so
    // that the declaration is loaded rather than merely present.
    std::fs::create_dir_all(dir.join("proof")).expect("makes the directory");
    std::fs::write(
        dir.join("proof/main.go"),
        r#"package main

import (
	"sort"

	"unitype"
	"unitype/demo"
)

func tally(words []string) demo.Tally {
	seen := map[string]bool{}
	for _, word := range words {
		seen[word] = true
	}
	list := []string{}
	for word := range seen {
		list = append(list, word)
	}
	sort.Strings(list)
	return demo.Tally{Total: int64(len(words)), Seen: list}
}

func main() {
	unitype.Main(unitype.Proofs{"tally": unitype.Proves(tally)})
}
"#,
    )
    .expect("writes the proof");
    compile_go(&dir);
    dir
}

/// A dispatcher pointed at the compiled Go proof, kept alive or not.
fn go_dispatcher(dir: &Path, persistent: bool) -> Dispatcher {
    let program = dir.join("proof.bin");
    dispatcher_for(
        Environment::subprocess("go", "go", program.to_str().expect("a path"), &[]),
        dir,
        persistent,
    )
}

#[tokio::test]
async fn the_generated_go_harness_is_reachable_as_a_proof_too() {
    if !have_go() {
        eprintln!("no go of 1.24 or later on this machine; skipping");
        return;
    }

    let dir = generated_go_module("generated_go_oneshot");
    let answer = go_dispatcher(&dir, false)
        .call(
            &"demo::tally".parse().unwrap(),
            vec![words(&["a", "b", "a"])],
            &Policy::Default,
        )
        .await
        .expect("answers");

    // Checked against the signature on the way back, so this really is a Tally
    // rather than something Tally-shaped.
    assert_eq!(answer.value.get("total"), Some(&Value::Int(3)));
    assert_eq!(
        answer.value.get("seen"),
        Some(&words(&["a", "b"])),
        "{:?}",
        answer.value
    );
}

#[tokio::test]
async fn the_generated_go_harness_serves_a_worker_without_changing() {
    if !have_go() {
        return;
    }

    let dir = generated_go_module("generated_go_worker");
    let dispatcher = go_dispatcher(&dir, true);

    for (input, total) in [(&["a"][..], 1), (&["a", "b"][..], 2), (&["é", "é"][..], 2)] {
        let answer = dispatcher
            .call(
                &"demo::tally".parse().unwrap(),
                vec![words(input)],
                &Policy::Default,
            )
            .await
            .expect("answers");
        assert_eq!(answer.value.get("total"), Some(&Value::Int(total)));
    }

    assert_eq!(
        dispatcher.workers().running().await,
        1,
        "three calls, one process"
    );
}

#[tokio::test]
async fn a_go_proof_that_panics_is_reported_as_failing_not_as_a_broken_environment() {
    if !have_go() {
        return;
    }

    let dir = generated_go_module("generated_go_panics");
    std::fs::write(
        dir.join("proof/main.go"),
        r#"package main

import (
	"unitype"
	"unitype/demo"
)

func tally(words []string) demo.Tally {
	panic("the tally went wrong")
}

func main() {
	unitype.Main(unitype.Proofs{"tally": unitype.Proves(tally)})
}
"#,
    )
    .expect("writes");
    compile_go(&dir);

    let failed = go_dispatcher(&dir, true)
        .call(
            &"demo::tally".parse().unwrap(),
            vec![words(&["a"])],
            &Policy::Default,
        )
        .await;

    assert!(
        failed
            .as_ref()
            .is_err_and(|e| e.to_string().contains("the tally went wrong")),
        "{failed:?}"
    );
}

#[tokio::test]
async fn a_go_proof_that_finds_nothing_answers_with_an_empty_list_not_null() {
    if !have_go() {
        return;
    }

    // `append` starts from nil, so a proof that keeps nothing holds a nil
    // slice, which `encoding/json` would write as null.
    let dir = generated_go_module("generated_go_nothing");
    std::fs::write(
        dir.join("proof/main.go"),
        r#"package main

import (
	"unitype"
	"unitype/demo"
)

func tally(words []string) demo.Tally {
	var seen []string
	for _, word := range words {
		if word != "" {
			seen = append(seen, word)
		}
	}
	return demo.Tally{Total: int64(len(seen)), Seen: seen}
}

func main() {
	unitype.Main(unitype.Proofs{"tally": unitype.Proves(tally)})
}
"#,
    )
    .expect("writes");
    compile_go(&dir);

    let answer = go_dispatcher(&dir, false)
        .call(
            &"demo::tally".parse().unwrap(),
            vec![words(&[""])],
            &Policy::Default,
        )
        .await
        .expect("answers");
    assert_eq!(answer.value.get("total"), Some(&Value::Int(0)));
    assert_eq!(
        answer.value.get("seen"),
        Some(&words(&[])),
        "{:?}",
        answer.value
    );
}

#[tokio::test]
async fn a_generated_go_proof_is_held_to_the_signature_like_any_other() {
    if !have_go() {
        return;
    }

    let dir = generated_go_module("generated_go_wrong");
    // Replace the proof with one that returns the wrong shape. The generated
    // struct would have stopped this; going around it by answering with raw
    // JSON should not get past the boundary check.
    std::fs::write(
        dir.join("proof/main.go"),
        r#"package main

import "unitype"

func wrong(words []string) unitype.Json {
	return unitype.Json(`{"total":"not a number"}`)
}

func main() {
	unitype.Main(unitype.Proofs{"tally": unitype.Proves(wrong)})
}
"#,
    )
    .expect("writes");
    compile_go(&dir);

    let failed = go_dispatcher(&dir, false)
        .call(
            &"demo::tally".parse().unwrap(),
            vec![words(&["a"])],
            &Policy::Default,
        )
        .await;

    assert!(
        failed
            .as_ref()
            .is_err_and(|e| e.to_string().contains("not a")),
        "{failed:?}"
    );
}

#[test]
fn the_go_harness_refuses_what_it_does_not_understand_and_keeps_answering() {
    use std::io::Write as _;

    if !have_go() {
        return;
    }
    let dir = generated_go_module("generated_go_refuses");

    // One stream, several messages, a mistake in most of them: each gets an
    // answer on a line of its own, and none of them ends the process.
    let requests = [
        r#"{"unitype": "2", "kind": "invoke", "entry": "tally", "args": [[]]}"#,
        r#"{"unitype": "1", "kind": "ping"}"#,
        r#"{"unitype": "1", "kind": "invoke", "entry": "nothing", "args": []}"#,
        "this is not a message",
        r#"{"unitype": "1", "kind": "invoke", "entry": "tally", "args": []}"#,
        r#"{"unitype": "1", "kind": "invoke", "entry": "tally", "args": [[1]]}"#,
        r#"{"unitype": "1", "kind": "invoke", "entry": "tally", "args": [["a", "b"]]}"#,
    ];
    let mut child = std::process::Command::new(dir.join("proof.bin"))
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .spawn()
        .expect("starts the proof");
    {
        let mut stdin = child.stdin.take().expect("a pipe");
        for request in requests {
            writeln!(stdin, "{request}").expect("writes");
        }
    }
    let output = child.wait_with_output().expect("finishes");
    assert!(output.status.success(), "a refusal is not a broken process");

    let answers: Vec<serde_json::Value> = String::from_utf8(output.stdout)
        .expect("text")
        .lines()
        .map(|line| serde_json::from_str(line).expect("one JSON message to a line"))
        .collect();
    assert_eq!(answers.len(), requests.len(), "{answers:?}");

    let code = |n: usize| answers[n]["error"]["code"].as_str().unwrap_or_default();
    assert_eq!(code(0), "bad_version", "{}", answers[0]);
    assert_eq!(code(1), "bad_kind", "{}", answers[1]);
    assert_eq!(code(2), "no_such_entry", "{}", answers[2]);
    assert!(
        answers[2]["error"]["message"]
            .as_str()
            .is_some_and(|m| m.contains("tally")),
        "it says what it does prove: {}",
        answers[2]
    );
    assert_eq!(code(3), "bad_request", "{}", answers[3]);
    assert_eq!(code(4), "bad_arguments", "{}", answers[4]);
    assert_eq!(code(5), "bad_argument", "{}", answers[5]);
    assert_eq!(answers[6]["ok"], true, "{}", answers[6]);
    assert_eq!(answers[6]["value"]["total"], 2, "{}", answers[6]);
}
