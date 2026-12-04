//! Re-evaluate one observation while keeping the original ticket available.
use crate::{consult, json_input, worked};
use num_bigint::BigInt;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::io::Read;

pub(super) fn read_request(path: &str) -> Result<(Vec<u8>, Value), String> {
    let bytes = if path == "-" {
        let mut bytes = Vec::new();
        std::io::stdin()
            .lock()
            .read_to_end(&mut bytes)
            .map_err(|e| e.to_string())?;
        bytes
    } else {
        std::fs::read(path).map_err(|e| format!("{path}: {e}"))?
    };
    let value = json_input::parse(&bytes).map_err(|e| format!("{path}: {e}"))?;
    Ok((bytes, value))
}

fn edit_row(
    inputs: &mut [String],
    field: &str,
    position: &str,
    value: &str,
) -> Result<Value, String> {
    let count = inputs.len() / 2;
    let column = position
        .parse::<usize>()
        .ok()
        .filter(|n| (1..=count).contains(n))
        .ok_or_else(|| format!("Choose an existing column from 1 through {count}."))?;
    let start = 2 * (column - 1);
    let (slot, fixed) = if field == "coordinate" {
        (start + 1, start)
    } else {
        (start, start + 1)
    };
    let previous = worked::integer(&inputs[slot], field)?;
    let next = worked::integer(value, field)?;
    let factor = worked::integer(&inputs[fixed], "the fixed factor")?;
    let displacement = &next - &previous;
    let difference = &factor * &displacement;
    inputs[slot] = value.to_owned();
    let reason = format!("Column {column}: {field} {previous} → {next}. Its change {displacement} times the fixed factor {factor} moves the reading by {difference}.");
    Ok(
        json!({"field":field,"column":column,"from":previous.to_string(),"to":next.to_string(),
        "displacement":displacement.to_string(),"fixed_factor":factor.to_string(),
        "reading_change":difference.to_string(),"explanation":reason,
        "declaration":if field=="coordinate" {"CleanPeaches.SignedEdit.coordinate"} else {"CleanPeaches.SignedEdit.coefficient"}}),
    )
}

fn edit_sample(
    inputs: &mut Vec<String>,
    op: &str,
    address: &str,
    amount: Option<&str>,
) -> Result<Value, String> {
    let address = worked::integer(address, "the old address")?;
    let next = amount
        .map(|s| worked::rational(s, "the measured mass"))
        .transpose()?;
    let mut previous = None;
    let mut retained = inputs[..3].to_vec();
    for sample in &inputs[3..] {
        let (slot, value) = sample
            .split_once('=')
            .ok_or("Expected an old address and mass.")?;
        if worked::integer(slot, "the old sample address")? == address {
            previous = Some(worked::rational(value, "the old mass")?);
        } else {
            retained.push(sample.clone());
        }
    }
    match (op, &previous) {
        ("measure", Some(old)) if Some(old) != next.as_ref() => {
            return Err(format!(
            "Old hook {address} already has mass {old}. Use remeasure to record a new observation."
        ))
        }
        ("remeasure" | "unmeasure", None) => {
            return Err(format!(
                "Old hook {address} has no recorded measurement to revise."
            ))
        }
        _ => {}
    }
    if let Some(mass) = &next {
        retained.push(format!("{address}={mass}"));
    }
    let old_text = previous.as_ref().map(ToString::to_string);
    let new_text = next.as_ref().map(ToString::to_string);
    let reason = format!(
        "Old hook {address}: {} → {}.",
        old_text.as_deref().unwrap_or("unmeasured"),
        new_text.as_deref().unwrap_or("unmeasured")
    );
    *inputs = retained;
    Ok(
        json!({"field":op,"old_address":address.to_string(),"from":old_text,"to":new_text,"explanation":reason}),
    )
}

fn apply_edit(key: &str, inputs: &mut Vec<String>, edit: &[String]) -> Result<Value, String> {
    let fields: Vec<_> = edit.iter().map(String::as_str).collect();
    let (index, field, new_value) = match (key, fields.as_slice()) {
        (worked::ROW, [field @ ("coordinate" | "coefficient"), col, value]) => {
            return edit_row(inputs, field, col, value)
        }
        (worked::SLICE, [op @ ("measure" | "remeasure"), addr, amount]) => {
            return edit_sample(inputs, op, addr, Some(amount))
        }
        (worked::SLICE, ["unmeasure", addr]) => {
            return edit_sample(inputs, "unmeasure", addr, None)
        }
        (worked::SLICE, ["shift", change]) => (2, "shift", *change),
        (worked::SLICE, [side @ ("old-address" | "new-address"), addr]) => {
            let previous = json!({"side":inputs[0],"address":inputs[1]});
            inputs[0] = side.trim_end_matches("-address").into();
            inputs[1] = (*addr).into();
            return Ok(
                json!({"field":"address","from":previous,"to":{"side":inputs[0],"address":addr},
                "explanation":format!("Look up address {addr} on the {} board.",inputs[0])}),
            );
        }
        (worked::SCALE, ["dimension", n]) => (0, "dimension", *n),
        (worked::SCALE, ["factor", d]) => (1, "factor", *d),
        (worked::SCALE, [relation @ ("exact" | "at-most"), amount]) => {
            let old_relation = if inputs.len() == 4 {
                "at-most"
            } else {
                "exact"
            };
            let old_amount = inputs.last().ok_or("Missing unit-box amount.")?.clone();
            inputs.truncate(2);
            if *relation == "at-most" {
                inputs.push("at-most".into());
            }
            inputs.push((*amount).to_owned());
            let reason = match (old_relation, *relation) {
                ("at-most", "exact") => "Equality is newly supplied. The earlier ceiling alone leaves the actual integral open.",
                ("exact", "at-most") => "The edited premise gives a ceiling. Scale the ceiling in the same direction.",
                _ => "Recompute the chart using the stated unit-box premise.",
            };
            return Ok(
                json!({"field":"unit_amount","from":{"relation":old_relation,"value":old_amount},
                "to":{"relation":relation,"value":amount},"explanation":reason}),
            );
        }
        (worked::IDEAL, ["index", n]) => (0, "ideal index", *n),
        (worked::IDEAL, ["coordinates", k]) => (1, "selected coordinates", *k),
        (worked::SLOPE, ["old-reading", n]) => (0, "old reading", *n),
        (worked::SLOPE, ["displacement", d]) => (1, "coordinate displacement", *d),
        (worked::SLOPE, ["new-reading", n]) => (2, "new reading", *n),
        _ => {
            return Err(format!(
                "Unknown edit for {key}: {}. See CHANGES.md for the fields on this ticket.",
                edit.join(" ")
            ))
        }
    };
    let previous = std::mem::replace(&mut inputs[index], new_value.to_owned());
    Ok(json!({"field":field,"from":previous,"to":new_value,
        "explanation":format!("Change {field} from {previous} to {new_value}.")}))
}

fn before_reading(work: &Value) -> String {
    let text = |field: &str| work[field].as_str().unwrap_or("unmeasured");
    match work["question"].as_str() {
        Some(worked::ROW) => format!("{} = {}.", text("expression"), text("reading")),
        Some(worked::SLICE) => format!(
            "Old hook {} → new hook {}. Mass {}.",
            text("old_address"),
            text("new_address"),
            text("mass")
        ),
        _ => text("answer").to_owned(),
    }
}

// The only fields used to execute a ticket are its profile, question, checkpoint
// and inputs. Extra terms retain their original issuer and observation scope.
fn carried_context(original: &Value, parent: &str) -> (Vec<Value>, Vec<String>) {
    let trace = &original["derivation"];
    let usual_fields = [
        "profile",
        "parent_request_sha256",
        "edit",
        "implementation",
        "earlier_context",
    ];
    let previous = (trace["profile"] == "clean-peaches.derivation/1"
        && trace
            .as_object()
            .is_some_and(|x| x.keys().all(|k| usual_fields.contains(&k.as_str()))))
    .then(|| trace["earlier_context"].as_array())
    .flatten();
    let mut contexts = previous.cloned().unwrap_or_default();
    let extras: serde_json::Map<_, _> = original
        .as_object()
        .into_iter()
        .flatten()
        .filter(|(k, _)| {
            !matches!(k.as_str(), "profile" | "question" | "checkpoint" | "inputs")
                && !(k.as_str() == "derivation" && previous.is_some())
        })
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect();
    let names = extras.keys().cloned().collect();
    if !extras.is_empty() {
        contexts.push(json!({"request_sha256":parent,"fields":extras}));
    }
    (contexts, names)
}

pub(super) fn compare(
    path: &str,
    edit: &[String],
    sources: &[(&str, &str)],
) -> Result<Value, String> {
    let (bytes, original) = read_request(path)?;
    let before = consult(&original, sources)?;
    let prior_inputs = original["inputs"]
        .as_array()
        .ok_or("This ticket needs an explicit array of worked inputs before it can be edited.")?;
    let mut inputs = prior_inputs
        .iter()
        .map(|v| {
            v.as_str()
                .map(str::to_owned)
                .ok_or("Each input must be exact text.")
        })
        .collect::<Result<Vec<_>, _>>()?;
    let key = before["work"]["question"]
        .as_str()
        .ok_or("This entry has no worked reading to edit.")?;
    let witness = apply_edit(key, &mut inputs, edit)?;
    let parent = format!("sha256:{:x}", Sha256::digest(&bytes));
    let (context, prior_fields) = carried_context(&original, &parent);
    let release = include_bytes!("../../checkpoints/changes.sources.sha256");
    let implementation = json!({"file":"checkpoints/changes.sources.sha256",
        "sha256":format!("sha256:{:x}",Sha256::digest(release))});
    let mut revised = json!({"profile":"clean-peaches.consult/1","question":original["question"],
        "inputs":inputs,"derivation":{"profile":"clean-peaches.derivation/1",
        "parent_request_sha256":parent,"edit":edit,"implementation":implementation,"earlier_context":context}});
    if let Some(checkpoint) = original.get("checkpoint") {
        revised["checkpoint"] = checkpoint.clone();
    }
    let after = consult(&revised, sources)?;
    let old_work = &before["work"];
    let new_work = &after["work"];
    if let Some(change) = witness["reading_change"].as_str() {
        let number = |v: &Value| -> Result<BigInt, String> {
            worked::integer(
                v["reading"].as_str().ok_or("Missing signed row reading.")?,
                "the row reading",
            )
        };
        if number(new_work)? - number(old_work)? != worked::integer(change, "the predicted change")?
        {
            return Err(
                "The recomputed readings disagree with the signed one-column update.".into(),
            );
        }
    }
    let mut reading = format!(
        "Before  {}\nEdit    {}\nAfter   {}",
        before_reading(old_work),
        witness["explanation"]
            .as_str()
            .ok_or("Missing edit explanation.")?,
        after["reading"]
            .as_str()
            .ok_or("Missing changed reading.")?
    );
    if !prior_fields.is_empty() {
        let names = prior_fields
            .iter()
            .map(|k| k.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        reading.push_str(&format!(
            "\nEarlier request fields to review for this use: {names}."
        ));
    }
    Ok(
        json!({"profile":"clean-peaches.change/1","parent_request_sha256":parent,"edit":edit,
        "implementation":implementation,
        "before":{"request":original,"work":old_work},"after":{"request":revised,"work":new_work},
        "record":before["record"],"witness":witness,"prior_fields_to_review":prior_fields,"reading":reading}),
    )
}
