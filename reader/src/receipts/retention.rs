//! A report may keep old successes at a coarser reading only if its
//! positive answer holds throughout each group containing such a success.

use super::{digest, Board};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

#[derive(Default)]
struct Group {
    states: usize,
    required: Option<usize>,
    missing: Option<usize>,
}

fn chapter(
    data: &[u8],
    board: &Board,
    earlier: &str,
    keep: &str,
    target: &str,
    yes: &str,
) -> Result<Value, String> {
    if board.states.is_empty() {
        return Err("A comparison needs at least one listed state.".into());
    }
    for question in [earlier, target] {
        if board
            .questions
            .iter()
            .filter(|q| q.as_str() == question)
            .count()
            != 1
        {
            return Err(format!("Expected exactly one question named {question:?}."));
        }
    }
    let mut ids = BTreeSet::new();
    let mut groups: BTreeMap<&str, Group> = BTreeMap::new();
    let mut positives = 0;
    let mut supported = 0;
    for (i, state) in board.states.iter().enumerate() {
        if !ids.insert(&state.id) {
            return Err(format!("State {:?} occurs twice.", state.id));
        }
        let group = groups.entry(&state.reading).or_default();
        group.states += 1;
        if state.label(earlier)? == keep {
            group.required.get_or_insert(i + 1);
            positives += 1;
        }
        if state.label(target)? != yes {
            group.missing.get_or_insert(i + 1);
        } else {
            supported += 1;
        }
    }

    let mut conflict = None;
    let mut required = 0;
    let mut optional = 0;
    let mut incompatible = 0;
    let mut rows = Vec::with_capacity(groups.len());
    for (reading, group) in groups {
        let must = group.required.is_some();
        let may = group.missing.is_none();
        required += usize::from(must);
        optional += usize::from(!must && may);
        if let (Some(source), Some(miss)) = (group.required, group.missing) {
            conflict.get_or_insert((reading, source, miss));
            incompatible += 1;
        }
        rows.push(json!({"reading":reading, "states":group.states,
            "positive_required":must, "positive_supported":may}));
    }
    let qty = |n: usize, word: &str| format!("{n} {word}{}", if n == 1 { "" } else { "s" });
    let (status, answer, witness) = match conflict {
        Some((reading, source, miss)) => (
            "conflict",
            format!("No. At reading {reading:?}, row {source} needs a positive report and row {miss} lacks the selected target label."),
            json!({"reading":reading, "earlier_positive_row":source, "target_miss_row":miss}),
        ),
        None if positives == 0 => (
            "no_earlier_match",
            "No listed row has the selected earlier label. There is no positive case here to preserve.".to_owned(),
            Value::Null,
        ),
        None => (
            "supported",
            format!("Yes on the listed rows. A positive report is required at {} and optional at {} more.", qty(required,"reading"),optional),
            Value::Null,
        ),
    };
    let record = json!({
        "key":"board.retention",
        "question":format!("Can a report using only the reading keep every {earlier:?} = {keep:?} while staying within {target:?} = {yes:?}?"),
        "given":format!("The board has {} and {}. Labels are exact text. Row numbers start at one.",qty(board.states.len(),"state"),qty(rows.len(),"distinct reading")),
        "answer":answer,
        "limit":"This compares supplied labels on this board. A different label can mean open. The check establishes neither the underlying facts nor coverage outside these rows.",
        "source":"CleanPeaches/Translation/Replacement.lean",
        "declaration":"CleanPeaches.Layer.replacement_iff",
        "also":["CleanPeaches.Layer.no_replacement_iff","CleanPeaches.Layer.replacement_bounds"],
        "tags":["retention","replacement","witness"],
        "comparison":{
            "board_sha256":digest(data),
            "earlier":{"question":earlier,"label":keep,"matches":positives},
            "target":{"question":target,"label":yes,"matches":supported},
            "status":status,
            "replacement_exists":conflict.is_none(),
            "conflicting_readings":incompatible,
            "first_conflict":witness,
            "groups":rows
        }
    });
    Ok(json!({"chapter":"Keeping a positive result","revision":1,"entries":[record]}))
}

/// Supply the generated chapter to the ordinary reader. Its content hash
/// includes the final newline emitted by the --chapter option.
pub(crate) fn run(
    path: &Path,
    earlier: &str,
    keep: &str,
    target: &str,
    yes: &str,
    flags: &[String],
) -> Result<String, String> {
    let mode = match flags {
        [] => "",
        [s] if s == "--chapter" || s == "--record" => s.as_str(),
        _ => return Err(crate::USAGE.into()),
    };
    let (bytes, board) = crate::json_input::read(path)?;
    let value = chapter(&bytes, &board, earlier, keep, target, yes)?;
    let mut raw = serde_json::to_string_pretty(&value).map_err(|e| e.to_string())?;
    if mode == "--chapter" {
        return Ok(raw);
    }
    raw.push('\n');
    let mut args = Vec::new();
    if !mode.is_empty() {
        args.push(mode.to_owned());
    }
    args.push("board.retention".to_owned());
    crate::lookup(&args, &[("retention.json", &raw)])
}

#[cfg(test)]
mod tests {
    use super::*;

    fn apply(board: &Value) -> Result<Value, String> {
        let bytes = serde_json::to_vec(board).unwrap();
        let parsed = crate::json_input::parse(&bytes).unwrap();
        Ok(
            chapter(&bytes, &parsed, "old", "inside", "new", "inside")?["entries"][0]["comparison"]
                .clone(),
        )
    }

    fn sample() -> Value {
        json!({"questions":["old","new"],"states":[
            {"id":"a","reading":"137","answers":{"old":"inside","new":"inside"}},
            {"id":"b","reading":"137","answers":{"old":"open","new":"inside"}},
            {"id":"c","reading":"138","answers":{"old":"open","new":"inside"}},
            {"id":"d","reading":"139","answers":{"old":"open","new":"open"}}
        ]})
    }

    #[test]
    fn all_three_kinds_of_supported_replacement() {
        let r = apply(&sample()).unwrap();
        assert_eq!(r["status"], "supported");
        assert_eq!(r["replacement_exists"], true);
        assert!(r["first_conflict"].is_null());
        assert_eq!(
            r["groups"],
            json!([
                {"reading":"137","states":2,"positive_required":true,"positive_supported":true},
                {"reading":"138","states":1,"positive_required":false,"positive_supported":true},
                {"reading":"139","states":1,"positive_required":false,"positive_supported":false}
            ])
        );
    }

    #[test]
    fn a_missed_target_names_a_pair_even_if_one_row_suffices() {
        let mut data = sample();
        for row in [1, 0] {
            data["states"][row]["answers"]["new"] = json!("open");
            let r = apply(&data).unwrap();
            assert_eq!(r["replacement_exists"], false);
            assert_eq!(r["conflicting_readings"], 1);
            assert_eq!(
                r["first_conflict"],
                json!({
                    "reading":"137","earlier_positive_row":1,"target_miss_row":row+1
                })
            );
        }
    }

    #[test]
    fn vacuity_is_visible_and_an_unknown_cell_is_not_a_negative() {
        let mut data = sample();
        data["states"][0]["answers"]["old"] = json!("open");
        let r = apply(&data).unwrap();
        assert_eq!(r["status"], "no_earlier_match");
        assert_eq!(r["replacement_exists"], true);
        assert_eq!(r["earlier"]["matches"], 0);
        for bad in [Value::Null, json!(true), json!(1)] {
            data["states"][1]["answers"]["new"] = bad;
            assert!(apply(&data).is_err());
        }
        let mut data = sample();
        data["states"][1]["answers"]
            .as_object_mut()
            .unwrap()
            .remove("new");
        assert!(apply(&data).is_err());
        let mut data = sample();
        data["questions"] = json!(["old", "new", "old"]);
        assert!(apply(&data).is_err());
        data["questions"] = json!(["old", "new"]);
        data["states"][1]["id"] = json!("a");
        assert!(apply(&data).is_err());
        data["states"] = json!([]);
        assert!(apply(&data).is_err());
    }

    #[test]
    fn exhaust_all_labels_on_three_rows_against_visible_reports() {
        for readings in 0u8..8 {
            for earlier in 0u8..8 {
                for target in 0u8..8 {
                    let rows: Vec<_> = (0u8..3)
                        .map(|i| {
                            let label = |mask: u8| {
                                if mask & (1 << i) != 0 {
                                    "inside"
                                } else {
                                    "open"
                                }
                            };
                            json!({"id":i.to_string(),"reading":((readings>>i)&1).to_string(),
                            "answers":{"old":label(earlier),"new":label(target)}})
                        })
                        .collect();
                    let possible = (0u8..4).any(|visible| {
                        (0u8..3).all(|i| {
                            let report = visible & (1 << ((readings >> i) & 1)) != 0;
                            (earlier & (1 << i) == 0 || report)
                                && (!report || target & (1 << i) != 0)
                        })
                    });
                    let calc = apply(&json!({"questions":["old","new"],"states":rows})).unwrap();
                    assert_eq!(calc["replacement_exists"], possible);
                }
            }
        }
    }
}
