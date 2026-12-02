//! `unitype plan-check` — does this plan graph hold together?
//!
//! The file is read as a `plan::PlanGraph` first, the same way `validate` reads
//! data, so a graph with the wrong shape is reported as such. Then the plan rules
//! run against the project's signatures: every feed fits the input it fills, no
//! feed loops back, and every plan promises no sooner than its last input is due.

use std::path::PathBuf;

use serde_json::json;
use unitype_core::plan;

use super::{Output, named_type, read_one};
use crate::Failure;
use crate::project::Project;

/// Checks a plan graph file against the project's signatures.
pub fn run(project: &Project, file: PathBuf, out: &Output) -> Result<(), Failure> {
    let (name, ty) = named_type(project, "plan::PlanGraph")?;
    let raw = read_one(None, Some(file.clone()))?;
    let json = raw
        .to_json()
        .map_err(|e| Failure::check(format!("that data cannot be encoded: {e}")))?;
    let value = project
        .workspace
        .read(&json, &ty)
        .map_err(|e| Failure::check(format!("{} is not a {name}: {e}", file.display())))?;

    let shown = file.display().to_string();
    match plan::check(&project.workspace, &value) {
        Ok(()) => {
            out.result(json!({ "ok": true, "file": shown }), || {
                out.say(format!("{shown} checks out."));
            });
            Ok(())
        }
        Err(errors) => {
            let listed: Vec<String> = errors.iter().map(ToString::to_string).collect();
            if out.is_machine() {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&json!({
                        "ok": false,
                        "file": shown,
                        "problems": listed,
                    }))
                    .expect("encodes")
                );
                return Err(Failure::check(String::new()));
            }
            Err(Failure::check(format!(
                "{shown} does not check out:\n{}",
                listed
                    .iter()
                    .map(|p| format!("  {p}"))
                    .collect::<Vec<_>>()
                    .join("\n")
            )))
        }
    }
}
