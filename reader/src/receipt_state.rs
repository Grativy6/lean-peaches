//! Read a named state under the stated roster coverage, using a complete decoder.

#[cfg(test)]
mod census;
mod row_y_edit;

use serde::{Deserialize, Deserializer, Serialize};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

type Fields = BTreeMap<String, Value>;

#[derive(Default)]
enum ReadingField {
    #[default]
    Omitted,
    Null,
    Text(String),
}

fn reading_field<'de, D: Deserializer<'de>>(d: D) -> Result<ReadingField, D::Error> {
    Ok(match Option::<String>::deserialize(d)? {
        Some(s) => ReadingField::Text(s),
        None => ReadingField::Null,
    })
}

#[derive(Deserialize)]
struct Receipt {
    state: String,
    label: usize,
    #[serde(default, deserialize_with = "reading_field")]
    reading: ReadingField,
    #[serde(flatten)]
    fields: Fields,
}

#[derive(Deserialize)]
struct Row {
    reading: String,
    answers_in_label_order: Vec<String>,
    #[serde(flatten)]
    fields: Fields,
}

#[derive(Deserialize)]
struct Report {
    question: String,
    states: usize,
    reachable_readings: usize,
    labels_needed: usize,
    fixed_width_bits: u32,
    decoder: Vec<Row>,
    receipts: Vec<Receipt>,
    #[serde(flatten)]
    fields: Fields,
}

#[derive(Default)]
struct Column<'a> {
    rows: usize,
    witnessed: BTreeSet<&'a str>,
    unassigned: usize,
}

struct Tables<'a> {
    rows: BTreeMap<&'a str, &'a Row>,
    columns: Vec<Column<'a>>,
    open_roster: bool,
    codebook: Option<&'a str>,
}

fn assumption(open_roster: bool) -> &'static str {
    if open_roster {
        "All decoder rows are listed. Additional unlisted states may witness any cell."
    } else {
        "All named states are listed and every decoder cell has a witness."
    }
}

#[derive(Serialize)]
struct Possibility<'a> {
    reading: &'a str,
    answer: &'a str,
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    source_row_fields: &'a Fields,
}

#[derive(Serialize)]
struct Resolution<'a> {
    question: &'a str,
    state: &'a str,
    label: usize,
    input_reading: &'static str,
    reading_status: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    reading: Option<&'a str>,
    answer_status: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    answer: Option<&'a str>,
    possibilities: Vec<Possibility<'a>>,
    assumption: &'static str,
    receipt_sha256: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    checked_codebook_sha256: Option<&'a str>,
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    source_report_fields: &'a Fields,
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    source_state_fields: &'a Fields,
}

impl Report {
    fn verify_codebook(&self, rows: &BTreeMap<&str, &Row>) -> Result<Option<&str>, String> {
        let Some(value) = self.fields.get("codebook_sha256") else {
            return Ok(None);
        };
        let claimed = value
            .as_str()
            .ok_or("A named codebook must carry its digest as text.")?;
        let ordered: Vec<_> = rows
            .iter()
            .map(|(name, row)| (*name, &row.answers_in_label_order))
            .collect();
        let bytes = serde_json::to_vec(&("clean-peaches.codebook/1", &self.question, ordered))
            .map_err(|e| e.to_string())?;
        if claimed != format!("sha256:{:x}", Sha256::digest(&bytes)) {
            return Err("The question and ordered answers differ from the named codebook.".into());
        }
        Ok(Some(claimed))
    }

    fn tables(&self) -> Result<Tables<'_>, String> {
        let open_roster = match self.fields.get("coverage") {
            None => false, // Historical complete-report format.
            Some(Value::String(s)) if s == "complete" => false,
            Some(Value::String(s)) if s == "open-roster" => true,
            Some(_) => return Err("Exact alternatives require a complete decoder. Use complete for a full roster, or open-roster when additional states may witness cells. A decoder excerpt alone cannot settle this question.".into()),
        };
        if self.states != self.receipts.len() || self.reachable_readings != self.decoder.len() {
            return Err("The state or reading count differs from the supplied list.".into());
        }
        let width = self
            .decoder
            .iter()
            .map(|r| r.answers_in_label_order.len())
            .max()
            .unwrap_or(0);
        if self.labels_needed != width
            || self.fixed_width_bits != usize::BITS - width.saturating_sub(1).leading_zeros()
        {
            return Err(
                "The stated alphabet size or width disagrees with the decoder tables.".into(),
            );
        }
        let mut rows = BTreeMap::new();
        let mut columns: Vec<Column<'_>> = (0..width).map(|_| Column::default()).collect();
        for row in &self.decoder {
            if rows.insert(row.reading.as_str(), row).is_some() {
                return Err(format!("Duplicate decoder row {:?}.", row.reading));
            }
            let answers = &row.answers_in_label_order;
            if answers.is_empty() || answers.iter().collect::<BTreeSet<_>>().len() != answers.len()
            {
                return Err(format!(
                    "Row {:?} must contain distinct, reachable answers.",
                    row.reading
                ));
            }
            for column in &mut columns[..answers.len()] {
                column.rows += 1;
            }
        }
        let checked_codebook_sha256 = self.verify_codebook(&rows)?;
        let mut ids = BTreeSet::new();
        for receipt in &self.receipts {
            if !ids.insert(receipt.state.as_str()) {
                return Err(format!("Duplicate state {:?}.", receipt.state));
            }
            let column = columns.get_mut(receipt.label).ok_or_else(|| {
                format!(
                    "State {:?} has an out-of-range label {}.",
                    receipt.state, receipt.label
                )
            })?;
            if let ReadingField::Text(y) = &receipt.reading {
                let row = rows
                    .get(y.as_str())
                    .ok_or_else(|| format!("Unknown supplied reading {y:?}."))?;
                if receipt.label >= row.answers_in_label_order.len() {
                    return Err(format!(
                        "Label {} is unreachable on reading {y:?}.",
                        receipt.label
                    ));
                }
                column.witnessed.insert(y);
            } else {
                column.unassigned += 1;
            }
        }
        for (label, column) in columns.iter().enumerate() {
            if !open_roster && column.unassigned < column.rows - column.witnessed.len() {
                return Err(format!(
                    "Too few unassigned states to witness every decoder row at label {label}."
                ));
            }
        }
        Ok(Tables {
            rows,
            columns,
            open_roster,
            codebook: checked_codebook_sha256,
        })
    }

    fn resolve<'a>(&'a self, state: &str, sha256: String) -> Result<Resolution<'a>, String> {
        let Tables {
            rows,
            columns,
            open_roster,
            codebook,
        } = self.tables()?;
        let receipt = self
            .receipts
            .iter()
            .find(|mark| mark.state == state)
            .ok_or_else(|| format!("Unknown state {state:?}."))?;
        let column = &columns[receipt.label];
        let missing = column.rows - column.witnessed.len();
        let mut possibilities = Vec::new();
        for (y, row) in rows {
            let Some(answer) = row.answers_in_label_order.get(receipt.label) else {
                continue;
            };
            let possible = match &receipt.reading {
                ReadingField::Text(given) => y == given,
                // With no spare state, each unknown must cover a different missing row.
                _ => open_roster || column.unassigned > missing || !column.witnessed.contains(y),
            };
            if possible {
                possibilities.push(Possibility {
                    reading: y,
                    answer,
                    source_row_fields: &row.fields,
                });
            }
        }
        let first = possibilities
            .first()
            .ok_or("No feasible reading for this state.")?;
        let reading = (possibilities.len() == 1).then_some(first.reading);
        let answer = possibilities
            .iter()
            .all(|p| p.answer == first.answer)
            .then_some(first.answer);
        let input_reading = match &receipt.reading {
            ReadingField::Text(_) => "supplied",
            ReadingField::Null => "null",
            ReadingField::Omitted => "omitted",
        };
        let reading_status = match (&receipt.reading, reading) {
            (ReadingField::Text(_), _) => "supplied",
            (_, Some(_)) => "forced",
            _ => "unresolved",
        };
        Ok(Resolution {
            question: &self.question,
            state: &receipt.state,
            label: receipt.label,
            input_reading,
            reading_status,
            reading,
            answer_status: if answer.is_some() {
                "resolved"
            } else {
                "unresolved"
            },
            answer,
            possibilities,
            assumption: assumption(open_roster),
            receipt_sha256: sha256,
            checked_codebook_sha256: codebook,
            source_report_fields: &self.fields,
            source_state_fields: &receipt.fields,
        })
    }
}

impl Resolution<'_> {
    fn text(&self) -> String {
        let mut lines = vec![format!(
            "State {:?} carries label {} for {:?}.",
            self.state, self.label, self.question
        )];
        for option in &self.possibilities {
            lines.push(format!(
                "Reading {:?} gives {:?}.",
                option.reading, option.answer
            ));
        }
        lines.push(match (self.reading_status, self.answer) {
            ("supplied", _) => "The state supplied its reading.".into(),
            ("forced", _) => "Only this reading fits the stated coverage.".into(),
            (_, Some(answer)) => {
                format!("Every feasible reading gives {answer:?}. The reading remains unresolved.")
            }
            _ => "Different answers remain possible. The state's reading would select one.".into(),
        });
        if self.source_report_fields.contains_key("coverage") {
            lines.push(self.assumption.into());
        } else {
            lines.push(format!("Original report convention: {}", self.assumption));
        }
        if self.source_report_fields.keys().any(|k| k != "declaration")
            || !self.source_state_fields.is_empty()
            || self
                .possibilities
                .iter()
                .any(|p| !p.source_row_fields.is_empty())
        {
            lines.push("Source annotations accompany the JSON view.".into());
        }
        lines.join("\n")
    }
}

pub fn command(args: &[String]) -> Option<Result<String, String>> {
    let (json, rest) = match args.split_first() {
        Some((first, rest)) if first == "--json" => (true, rest),
        _ => (false, args),
    };
    match rest {
        [flag, path] if flag == "--receipt-info" => Some(catalog(Path::new(path))),
        [flag, path, state] if flag == "--read-state" => {
            Some(from_file(Path::new(path), state, json, None))
        }
        [flag, path, state, operation, amount] if flag == "--row-y-edit" => Some(from_file(
            Path::new(path),
            state,
            json,
            Some((operation, amount)),
        )),
        [flag, ..] if flag == "--read-state" => Some(Err(
            "Use [--json] --read-state RECEIPT_FILE_OR_DASH STATE.".into(),
        )),
        [flag, ..] if flag == "--row-y-edit" => Some(Err(
            "Use [--json] --row-y-edit RECEIPT_FILE_OR_DASH STATE add-to-y|subtract-from-y AMOUNT."
                .into(),
        )),
        _ => None,
    }
}

fn catalog(path: &Path) -> Result<String, String> {
    let (data, report): (_, Report) = crate::json_input::read(path)?;
    let tables = report.tables()?;
    let manifest = include_bytes!("../../checkpoints/named-receipts.sources.sha256");
    let info = serde_json::json!({
        "question":report.question,
        "states":report.receipts.iter().map(|m| &m.state).collect::<Vec<_>>(),
        "coverage":if tables.open_roster {"open-roster"} else {"complete"},
        "coverage_origin":if report.fields.contains_key("coverage") {"declared"} else {"original-format-assumption"},
        "assumption":assumption(tables.open_roster),
        "receipt_sha256":format!("sha256:{:x}",Sha256::digest(&data)),
        "checker_subject":format!("sha256:{:x}",Sha256::digest(manifest))
    });
    serde_json::to_string_pretty(&info).map_err(|e| e.to_string())
}

fn from_file(
    path: &Path,
    state: &str,
    json: bool,
    change_y: Option<(&str, &str)>,
) -> Result<String, String> {
    let (data, report): (_, Report) = crate::json_input::read(path)?;
    let result = report.resolve(state, format!("sha256:{:x}", Sha256::digest(&data)))?;
    if let Some((operation, amount)) = change_y {
        return row_y_edit::render(&result, operation, amount, json);
    }
    if json {
        serde_json::to_string_pretty(&result).map_err(|e| e.to_string())
    } else {
        Ok(result.text())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn report() -> Value {
        json!({"question":"x-even","states":4,"reachable_readings":2,"labels_needed":2,"fixed_width_bits":1,
            "decoder":[{"reading":"7","answers_in_label_order":["no","yes"]},
                       {"reading":"12","answers_in_label_order":["yes"]}],
            "receipts":[{"state":"s0","label":0},{"state":"s1","label":1},
                        {"state":"s2","label":0},{"state":"s3","label":0}]})
    }

    fn read(value: Value, name: &str) -> Result<Value, String> {
        let parsed: Report = serde_json::from_value(value).map_err(|e| e.to_string())?;
        serde_json::to_value(parsed.resolve(name, "fixture".into())?).map_err(|e| e.to_string())
    }

    #[test]
    fn a_change_to_y_is_applied_after_the_state_lookup() {
        let board: Report = serde_json::from_value(report()).unwrap();
        let fixed = board.resolve("s1", "fixture".into()).unwrap();
        let result: Value = serde_json::from_str(
            &row_y_edit::render(&fixed, "subtract-from-y", "3", true).unwrap(),
        )
        .unwrap();
        assert_eq!(result["source_state"]["reading"], "7");
        assert_eq!(result["new_reading"], "10");
        assert_eq!(result["x_even_answer"], "yes");
        let open = board.resolve("s0", "fixture".into()).unwrap();
        let output: Value =
            serde_json::from_str(&row_y_edit::render(&open, "add-to-y", "2", true).unwrap())
                .unwrap();
        assert!(output.get("new_reading").is_none());
        assert!(output.get("x_even_answer").is_none());
        assert_eq!(
            output["possibilities_after_edit"].as_array().unwrap().len(),
            2
        );
    }

    #[test]
    fn a_named_codebook_must_match_its_question_and_words() {
        let mut v = report();
        let basis = json!([
            "clean-peaches.codebook/1",
            "x-even",
            [["12", ["yes"]], ["7", ["no", "yes"]]]
        ]);
        let bytes = serde_json::to_vec(&basis).unwrap();
        let subject = format!("sha256:{:x}", Sha256::digest(&bytes));
        v["codebook_sha256"] = json!(subject);
        let seen = read(v.clone(), "s1").unwrap();
        assert_eq!(seen["checked_codebook_sha256"], subject);
        v["decoder"][1]["answers_in_label_order"][0] = json!("affirmative");
        assert!(read(v, "s0")
            .unwrap_err()
            .contains("differ from the named codebook"));
    }

    #[test]
    fn one_bit_can_leave_one_or_two_readings() {
        let ambiguous = read(report(), "s0").unwrap();
        assert_eq!(ambiguous["possibilities"].as_array().unwrap().len(), 2);
        assert!(ambiguous.get("answer").is_none());
        assert_eq!(ambiguous["reading_status"], "unresolved");
        let unique = read(report(), "s1").unwrap();
        assert_eq!(
            (unique["reading"].as_str(), unique["answer"].as_str()),
            (Some("7"), Some("yes"))
        );
        assert_eq!(unique["reading_status"], "forced");
    }

    #[test]
    fn the_last_unassigned_state_must_cover_the_outstanding_row() {
        let mut v = report();
        v["receipts"][2]["reading"] = json!("7");
        v["receipts"][3]["reading"] = json!("7");
        assert_eq!(read(v.clone(), "s0").unwrap()["reading"], "12");
        v["receipts"][0]["reading"] = json!("7");
        assert!(read(v, "s1").unwrap_err().contains("Too few unassigned"));
    }

    #[test]
    fn equal_answers_can_cross_readings_and_null_is_distinct_from_omission() {
        let mut v = report();
        v["decoder"][1]["answers_in_label_order"][0] = json!("no");
        v["receipts"][0]["reading"] = Value::Null;
        let result = read(v.clone(), "s0").unwrap();
        assert_eq!(result["input_reading"], "null");
        assert_eq!(result["answer"], "no");
        assert!(result.get("reading").is_none());
        v["receipts"][0].as_object_mut().unwrap().remove("reading");
        assert_eq!(read(v, "s0").unwrap()["input_reading"], "omitted");
    }

    #[test]
    fn empty_text_and_source_terms_survive_the_projection() {
        let mut v = report();
        v["decoder"][0]["reading"] = json!("");
        v["decoder"][0]["answers_in_label_order"][1] = json!("");
        v["decoder"][0]["scope"] = json!({"unit":"label"});
        v["permissions"] = json!({"local_replay":"allow","publication":null});
        v["receipts"][1]["reading"] = json!("");
        v["receipts"][1]["notes"] = Value::Null;
        let r = read(v, "s1").unwrap();
        assert_eq!(r["reading"], "");
        assert_eq!(r["answer"], "");
        assert_eq!(r["reading_status"], "supplied");
        assert_eq!(
            r["source_report_fields"]["permissions"]["publication"],
            Value::Null
        );
        assert!(r["source_state_fields"]
            .as_object()
            .unwrap()
            .contains_key("notes"));
        assert_eq!(
            r["possibilities"][0]["source_row_fields"]["scope"]["unit"],
            "label"
        );
    }
}
