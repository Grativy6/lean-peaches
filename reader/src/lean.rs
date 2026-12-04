use crate::{
    source::{Entry, Source},
    wire,
};
use serde::Deserialize;
use serde_json::{json, Value};
use std::{collections::BTreeSet, io::Write, process::Command};

pub type Fields = Vec<(String, String)>;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Reply {
    claim: String,
    fields: Fields,
    axioms: Vec<String>,
    lean: String,
}

fn lake(source: &Source) -> Command {
    let mut c = Command::new("lake");
    c.current_dir(&source.root);
    for key in [
        "LEAN_PATH",
        "LEAN_SRC_PATH",
        "LAKE_PACKAGES_URL_MAP",
        "RH_PROBE_LIB",
    ] {
        c.env_remove(key);
    }
    c
}

fn check_exit(output: &std::process::Output) -> Result<(), String> {
    if output.status.success() {
        return Ok(());
    }
    Err(format!(
        "Lean did not accept the replay.\n{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    ))
}

pub fn replay(
    source: &Source,
    claim: &str,
    entry: &Entry,
    inputs: &Fields,
    expected: Option<&Fields>,
) -> Result<Value, String> {
    let module = entry.module.as_deref().ok_or("Missing checked module.")?;
    let driver = entry.driver.as_deref().ok_or("Missing checked driver.")?;
    source.checked(&format!("{}.lean", module.replace('.', "/")))?;
    source.checked(driver)?;
    source.verify()?;
    let build = lake(source)
        .args(["build", module, "CleanPeaches.Replay"])
        .output()
        .map_err(|e| format!("lake: {e}"))?;
    check_exit(&build)?;
    let mut temp = tempfile::NamedTempFile::new().map_err(|e| e.to_string())?;
    serde_json::to_writer(&mut temp, &json!({"inputs":inputs,"expected":expected}))
        .map_err(|e| e.to_string())?;
    temp.flush().map_err(|e| e.to_string())?;
    let data = temp.into_temp_path();
    let output = lake(source)
        .args(["env", "lean", "-DwarningAsError=true", driver])
        .env("CLEAN_PEACHES_REPLAY_INPUT", &*data)
        .output()
        .map_err(|e| e.to_string())?;
    check_exit(&output)?;
    let text = std::str::from_utf8(&output.stdout).map_err(|e| e.to_string())?;
    let mut replies = text.lines().filter_map(|l| l.strip_prefix("PEACHES "));
    let mut r: Reply = wire::parse(
        replies
            .next()
            .ok_or("Lean returned no checked observation.")?
            .as_bytes(),
    )
    .map_err(|e| e.to_string())?;
    if replies.next().is_some() || r.claim != claim {
        return Err("Driver reported a different claim or several observations.".into());
    }
    if r.axioms
        .iter()
        .any(|s| !["propext", "Classical.choice", "Quot.sound"].contains(&s.as_str()))
    {
        return Err("Unexpected mathematical axiom.".into());
    }
    if r.fields.iter().map(|p| &p.0).collect::<BTreeSet<_>>().len() != r.fields.len() {
        return Err("Repeated answer field.".into());
    }
    if expected.is_some_and(|v| v != &r.fields) {
        return Err("Received fields differ from the checked literals.".into());
    }
    let pin = String::from_utf8(source.checked("lean-toolchain")?).map_err(|e| e.to_string())?;
    if !pin.trim().ends_with(&format!(":v{}", r.lean)) {
        return Err(format!(
            "Running Lean {} differs from pin {}",
            r.lean,
            pin.trim()
        ));
    }
    source.verify()?;
    r.axioms.sort();
    let status = match entry.scope.as_str() {
        "implication" => "checked_implication",
        "theorem" => "checked_theorem",
        "instance" => "checked_instance",
        _ => return Err("A replay needs an inspectable theorem or instance.".into()),
    };
    Ok(json!({"status":status,
        "fields":r.fields,"axioms":r.axioms,"lean":r.lean}))
}
