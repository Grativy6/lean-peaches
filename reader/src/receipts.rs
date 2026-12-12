use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

#[derive(Deserialize)]
struct State {
    id: String,
    reading: String,
    answers: BTreeMap<String, Value>,
}

#[derive(Deserialize)]
struct Board {
    questions: Vec<String>,
    #[serde(default)]
    subjects: BTreeMap<String, Value>,
    states: Vec<State>,
}

#[derive(Serialize)]
struct DecoderRow<'a> {
    reading: &'a str,
    answers_in_label_order: Vec<&'a str>,
}

#[derive(Serialize)]
struct Assigned<'a> {
    state: &'a str,
    reading: &'a str,
    label: usize,
}

#[derive(Serialize)]
struct Priced<'a> {
    question: &'a str,
    #[serde(skip_serializing_if = "Option::is_none")]
    subject: Option<&'a Value>,
    states: usize,
    reachable_readings: usize,
    labels_needed: usize,
    fixed_width_bits: u32,
    decoder: Vec<DecoderRow<'a>>,
    receipts: Vec<Assigned<'a>>,
    codebook_sha256: String,
    declaration: &'static str,
}

#[derive(Serialize, Deserialize)]
struct Packet {
    profile: String,
    question: String,
    codebook_sha256: String,
    reading: String,
    label: usize,
}

#[derive(Deserialize)]
struct Vocabulary {
    profile: String,
    source_codebook: String,
    destination_codebook: String,
    destination_question: String,
    answers_at: BTreeMap<String, BTreeMap<String, String>>,
}

fn digest(bytes: &[u8]) -> String {
    format!("sha256:{:x}", Sha256::digest(bytes))
}

fn encoded<T: Serialize>(value: &T) -> Result<Value, String> {
    serde_json::to_value(value).map_err(|e| e.to_string())
}

fn load<T: DeserializeOwned>(path: &Path) -> Result<T, String> {
    let bytes = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    crate::json_input::parse(&bytes).map_err(|e| format!("{}: {e}", path.display()))
}

fn measured<'a>(board: &'a Board, question: &'a str) -> Result<Priced<'a>, String> {
    if !board.questions.iter().any(|q| q == question) {
        return Err(format!("Unknown question '{question}' on this board."));
    }
    let mut ids = BTreeSet::new();
    let mut bins: BTreeMap<&str, BTreeMap<&str, usize>> = BTreeMap::new();
    let mut states = Vec::new();
    for state in &board.states {
        if !ids.insert(&state.id) {
            return Err(format!("State '{}' occurs twice.", state.id));
        }
        let answer = match state.answers.get(question) {
            Some(Value::String(s)) => s.as_str(),
            Some(Value::Null) => {
                return Err(format!(
                    "State '{}' marks '{question}' unanswered.",
                    state.id
                ))
            }
            None => {
                return Err(format!(
                    "State '{}' omits the answer to '{question}'.",
                    state.id
                ))
            }
            Some(_) => {
                return Err(format!(
                    "Use an exact text label for '{}' on state '{}'.",
                    question, state.id
                ))
            }
        };
        bins.entry(&state.reading)
            .or_default()
            .entry(answer)
            .or_insert(0);
        states.push((state, answer));
    }
    let largest = bins.values().map(|v| v.len()).max().unwrap_or(0);
    let fixed_width_bits = usize::BITS - largest.saturating_sub(1).leading_zeros();
    let mut decoder = Vec::new();
    for (reading, answers) in &mut bins {
        for (index, label) in answers.values_mut().enumerate() {
            *label = index;
        }
        decoder.push(DecoderRow {
            reading,
            answers_in_label_order: answers.keys().copied().collect(),
        });
    }
    // Arrays fix field order. Equal local tables share a digest even when hidden state IDs
    // or board enumeration order change. Exact answer spellings remain part of its identity.
    let rows: Vec<_> = decoder
        .iter()
        .map(|r| (r.reading, &r.answers_in_label_order))
        .collect();
    let bytes = serde_json::to_vec(&("clean-peaches.codebook/1", question, rows))
        .map_err(|e| e.to_string())?;
    let receipts = states
        .iter()
        .map(|(state, answer)| Assigned {
            state: &state.id,
            reading: &state.reading,
            label: bins[state.reading.as_str()][answer],
        })
        .collect();
    Ok(Priced {
        question,
        subject: board.subjects.get(question),
        states: states.len(),
        reachable_readings: bins.len(),
        labels_needed: largest,
        fixed_width_bits,
        decoder,
        receipts,
        codebook_sha256: digest(&bytes),
        declaration: "CleanPeaches.CorpusReceipt.bits_iff",
    })
}

impl Priced<'_> {
    fn row(&self, reading: &str) -> Result<&DecoderRow<'_>, String> {
        self.decoder
            .iter()
            .find(|r| r.reading == reading)
            .ok_or_else(|| format!("Reading '{reading}' is unreachable in this codebook."))
    }

    fn packet(&self, reading: &str, label: usize) -> Packet {
        Packet {
            profile: "clean-peaches.receipt/1".into(),
            question: self.question.into(),
            codebook_sha256: self.codebook_sha256.clone(),
            reading: reading.into(),
            label,
        }
    }

    fn message(&self, reading: &str, label: usize) -> Result<Value, String> {
        let mut out = encoded(&self.packet(reading, label))?;
        if let Some(subject) = self.subject {
            out["subject"] = subject.clone();
        }
        Ok(out)
    }

    fn decode(&self, packet: &Packet) -> Result<&str, String> {
        if packet.profile != "clean-peaches.receipt/1" {
            return Err("Unknown receipt profile.".into());
        }
        if packet.question != self.question || packet.codebook_sha256 != self.codebook_sha256 {
            return Err("The local codebook differs from the one named by the receipt.".into());
        }
        self.row(&packet.reading)?
            .answers_in_label_order
            .get(packet.label)
            .copied()
            .ok_or_else(|| {
                format!(
                    "Label {} is unreachable at reading '{}'.",
                    packet.label, packet.reading
                )
            })
    }
}

fn price(board: &Board, question: &str) -> Result<Value, String> {
    encoded(&measured(board, question)?)
}

pub fn from_file(path: &Path, question: &str) -> Result<Value, String> {
    price(&load(path)?, question)
}

/// Withhold selected readings while retaining the full roster, decoder, and their labels.
pub fn withheld(path: &Path, question: &str, states: &[String]) -> Result<Value, String> {
    let mut waiting: BTreeSet<&str> = states.iter().map(String::as_str).collect();
    if waiting.is_empty() || waiting.len() != states.len() {
        return Err("Choose one or more distinct state names after --withhold.".into());
    }
    let mut report = from_file(path, question)?;
    let marks = report["receipts"]
        .as_array_mut()
        .ok_or("Missing state roster.")?;
    for mark in marks {
        let name = mark["state"].as_str().ok_or("Missing state name.")?;
        if waiting.remove(name) {
            mark.as_object_mut()
                .ok_or("Expected a state record.")?
                .remove("reading");
        }
    }
    if let Some(name) = waiting.first() {
        return Err(format!("Unknown state {name:?} in the chosen board."));
    }
    report["coverage"] = "complete".into();
    Ok(report)
}

pub fn send(path: &Path, question: &str, state: &str) -> Result<Value, String> {
    let board: Board = load(path)?;
    let m = measured(&board, question)?;
    let assigned = m
        .receipts
        .iter()
        .find(|r| r.state == state)
        .ok_or_else(|| format!("Unknown state '{state}'."))?;
    m.message(assigned.reading, assigned.label)
}

pub fn read(path: &Path, receipt: &Path) -> Result<Value, String> {
    let board: Board = load(path)?;
    let raw: Value = load(receipt)?;
    let packet: Packet =
        serde_json::from_value(raw.clone()).map_err(|e| format!("{}: {e}", receipt.display()))?;
    let m = measured(&board, &packet.question)?;
    let answer = m.decode(&packet)?;
    let mut out = json!({"answer":answer,"packet":raw,"fixed_width_bits":m.fixed_width_bits});
    if let Some(subject) = m.subject {
        out["decoder_subject"] = subject.clone();
    }
    Ok(out)
}

pub fn translate(
    source: &Path,
    destination: &Path,
    receipt: &Path,
    vocabulary: &Path,
) -> Result<Value, String> {
    let source: Board = load(source)?;
    let destination: Board = load(destination)?;
    translate_with(&source, &destination, receipt, vocabulary, false)
}

/// Check a declaration against *one* roster without guessing that two
/// independently supplied lists of states are aligned.
pub fn translate_on_board(
    path: &Path,
    receipt: &Path,
    vocabulary: &Path,
) -> Result<Value, String> {
    let (bytes, board): (_, Board) = crate::json_input::read(path)?;
    let mut result = translate_with(&board, &board, receipt, vocabulary, true)?;
    result["translation"]["checked_board"] = json!({
        "sha256": digest(&bytes), "listed_states": board.states.len()
    });
    Ok(result)
}

/// Both questions have already been measured on this board. Check the
/// forward answer on every row, including those outside this packet.
fn check_roster(board: &Board, question: &str, map: &Vocabulary) -> Result<(), String> {
    for (index, row) in board.states.iter().enumerate() {
        let source = row.answers.get(question).and_then(Value::as_str);
        let target = row.answers.get(&map.destination_question).and_then(Value::as_str);
        let declared = map.answers_at.get(&row.reading)
            .and_then(|rules| source.and_then(|s| rules.get(s)));
        if target.is_none() || declared.map(String::as_str) != target {
            return Err(format!("Vocabulary fails at board row {}.", index + 1));
        }
    }
    Ok(())
}

fn translate_with(
    source: &Board,
    destination: &Board,
    receipt: &Path,
    vocabulary: &Path,
    check_all: bool,
) -> Result<Value, String> {
    let packet_bytes = std::fs::read(receipt).map_err(|e| format!("{}: {e}", receipt.display()))?;
    let vocab_bytes =
        std::fs::read(vocabulary).map_err(|e| format!("{}: {e}", vocabulary.display()))?;
    if check_all {
        crate::json_input::validate(&packet_bytes)
            .map_err(|e| format!("{}: {e}", receipt.display()))?;
    }
    let packet: Packet =
        serde_json::from_slice(&packet_bytes).map_err(|e| format!("{}: {e}", receipt.display()))?;
    let map: Vocabulary = crate::json_input::parse(&vocab_bytes)
        .map_err(|e| format!("{}: {e}", vocabulary.display()))?;
    if map.profile != "clean-peaches.vocabulary/1" {
        return Err("Unknown vocabulary profile.".into());
    }
    let from = measured(source, &packet.question)?;
    let answer = from.decode(&packet)?;
    let to = measured(destination, &map.destination_question)?;
    if from.codebook_sha256 != map.source_codebook || to.codebook_sha256 != map.destination_codebook
    {
        return Err("The vocabulary names different codebooks.".into());
    }
    if check_all {
        check_roster(source, &packet.question, &map)?;
    }
    let rule = map.answers_at.get(&packet.reading).ok_or_else(|| {
        format!(
            "No vocabulary was supplied at reading '{}'.",
            packet.reading
        )
    })?;
    let target = rule
        .get(answer)
        .ok_or_else(|| format!("No translation was supplied for '{answer}' at this reading."))?;
    let to_row = to.row(&packet.reading)?;
    let index = to_row
        .answers_in_label_order
        .iter()
        .position(|s| s == target)
        .ok_or("The named destination answer is unreachable at this reading.")?;
    let mut preimages = Vec::new();
    let mut omitted = Vec::new();
    for s in &from.row(&packet.reading)?.answers_in_label_order {
        match rule.get(*s) {
            Some(v) if v == target => preimages.push(*s),
            None => omitted.push(*s),
            _ => {}
        }
    }
    let reverse = if preimages.len() > 1 {
        "ambiguous"
    } else if omitted.is_empty() {
        "unique"
    } else {
        "unresolved"
    };
    let mut result = to.message(&packet.reading, index)?;
    let source_record: Value = serde_json::from_slice(&packet_bytes).map_err(|e| e.to_string())?;
    let terms: Value = serde_json::from_slice(&vocab_bytes).map_err(|e| e.to_string())?;
    result["translation"] = json!({"source_packet":source_record,"source_packet_sha256":digest(&packet_bytes),
        "vocabulary":terms,"vocabulary_sha256":digest(&vocab_bytes),"source_answer":answer,"destination_answer":target,
        "return_at_this_reading":reverse,"known_source_answers":preimages,"unmapped_source_answers":omitted});
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unchanged_codebooks_can_hide_a_new_answer_pair() {
        let mut board: Board = serde_json::from_value(json!({
            "questions":["a","b"],"states":[
                {"id":"1","reading":"r","answers":{"a":"x","b":"yes"}},
                {"id":"2","reading":"r","answers":{"a":"y","b":"no"}},
                {"id":"3","reading":"s","answers":{"a":"x","b":"no"}}
            ]
        })).unwrap();
        let map = Vocabulary {
            profile: "clean-peaches.vocabulary/1".into(),
            source_codebook: measured(&board, "a").unwrap().codebook_sha256,
            destination_codebook: measured(&board, "b").unwrap().codebook_sha256,
            destination_question: "b".into(),
            answers_at: serde_json::from_value(json!({
                "r":{"x":"yes","y":"no"},"s":{"x":"no"}
            })).unwrap(),
        };
        check_roster(&board, "a", &map).unwrap();
        board.states.push(serde_json::from_value(json!({
            "id":"4","reading":"r","answers":{"a":"x","b":"no"}
        })).unwrap());
        assert_eq!(map.source_codebook, measured(&board, "a").unwrap().codebook_sha256);
        assert_eq!(map.destination_codebook, measured(&board, "b").unwrap().codebook_sha256);
        assert!(check_roster(&board, "a", &map).unwrap_err().contains("row 4"));
    }

    #[test]
    fn two_readings_can_reuse_codes_and_each_receipt_decodes() {
        let board: Board = serde_json::from_value(json!({"questions":["q"],"states":[
            {"id":"a","reading":"left","answers":{"q":"x"}},{"id":"b","reading":"left","answers":{"q":"z"}},
            {"id":"c","reading":"right","answers":{"q":"y"}},{"id":"d","reading":"right","answers":{"q":"y"}}
        ]})).unwrap();
        let result = price(&board, "q").unwrap();
        assert_eq!(result["fixed_width_bits"], 1);
        assert_eq!(result["labels_needed"], 2);
        for (index, s) in board.states.iter().enumerate() {
            let row = result["decoder"]
                .as_array()
                .unwrap()
                .iter()
                .find(|v| v["reading"] == s.reading)
                .unwrap();
            let label = result["receipts"][index]["label"].as_u64().unwrap() as usize;
            assert_eq!(row["answers_in_label_order"][label], s.answers["q"]);
        }
    }

    #[test]
    fn absent_unanswered_and_present_empty_answers_remain_distinct() {
        let mut board: Board =
            serde_json::from_value(json!({"questions":["q"],"states":[]})).unwrap();
        assert_eq!(price(&board, "q").unwrap()["labels_needed"], 0);
        board
            .states
            .push(serde_json::from_value(json!({"id":"one","reading":"","answers":{}})).unwrap());
        assert!(price(&board, "q").unwrap_err().contains("omits"));
        board.states[0].answers.insert("q".into(), Value::Null);
        assert!(price(&board, "q").unwrap_err().contains("unanswered"));
        board.states[0].answers.insert("q".into(), json!(""));
        let r = price(&board, "q").unwrap();
        assert_eq!(r["labels_needed"], 1);
        assert_eq!(r["fixed_width_bits"], 0);
    }
}
