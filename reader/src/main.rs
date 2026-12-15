mod multipliers;
mod receipts;
mod receipt_state;
mod json_input;
mod worked;
mod change;

use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{env, io::{self, Write}, process::ExitCode};

const USAGE: &str = "Usage: clean-peaches-reader [--index FILE_OR_DIRECTORY]... [--list | --shelf [QUESTION_KEY ...] | --find TEXT | [--json | --record | --brief] QUESTION_OR_DECLARATION | --record-at CHECKPOINT QUESTION | --record-with MANIFEST QUESTION | --multipliers MODULUS [COORDINATE ...] | --consult REQUEST | [--json] --change REQUEST FIELD VALUES | --retain-on-board BOARD EARLIER LABEL TARGET LABEL [--chapter | --record] | --receipt BOARD QUESTION [--withhold STATE ...] | --receipt-info REPORT | [--json] --read-state REPORT STATE | [--json] --row-y-edit REPORT STATE add-to-y|subtract-from-y AMOUNT | --send-receipt BOARD QUESTION STATE | --read-receipt BOARD PACKET | --translate-receipt FROM TO PACKET VOCABULARY | --translate-on-board BOARD PACKET VOCABULARY | [--json] --work KEY INPUTS]";

const CHAPTERS: &[(&str, &str)] = &[
    ("first-fibre.json", include_str!("../keystones/first-fibre.json")),
    ("shift-volume.json", include_str!("../keystones/shift-volume.json")),
    ("regular-chart.json", include_str!("../keystones/regular-chart.json")),
    ("content-scale.json", include_str!("../keystones/content-scale.json")),
    ("unit-box.json", include_str!("../keystones/unit-box.json")),
    ("ordinary-rh.json", include_str!("../keystones/ordinary-rh.json")),
    ("worked-handoffs.json", include_str!("../keystones/worked-handoffs.json")),
    ("signed-change.json", include_str!("../keystones/signed-change.json")),
    ("named-receipts.json", include_str!("../keystones/named-receipts.json")),
    ("workshop.json", include_str!("../keystones/workshop.json")),
    ("clock-lab.json", include_str!("../keystones/clock-lab.json")),
    ("visitors.json", include_str!("../keystones/visitors.json")),
    ("ribbons.json", include_str!("../keystones/ribbons.json")),
    ("point-and-ring.json", include_str!("../keystones/point-and-ring.json")),
];

// An unchanged record keeps its first released subject. A pair can choose another
// checkpoint explicitly when that checkpoint also commits to the same index bytes.
const CHECKPOINTS: &[(&str, &str)] = &[
    ("fixed-quadric", include_str!("../../checkpoints/fixed-quadric.sources.sha256")),
    ("content-scale", include_str!("../../checkpoints/content-scale.sources.sha256")),
    ("unit-box", include_str!("../../checkpoints/unit-box.sources.sha256")),
    ("ordinary-rh", include_str!("../../checkpoints/ordinary-rh.sources.sha256")),
    ("handoff", include_str!("../../checkpoints/handoff.sources.sha256")),
    ("changes", include_str!("../../checkpoints/changes.sources.sha256")),
    ("named-receipts", include_str!("../../checkpoints/named-receipts.sources.sha256")),
    ("workshop", include_str!("../../checkpoints/workshop.sources.sha256")),
    ("clock-lab", include_str!("../../checkpoints/clock-lab.sources.sha256")),
    ("visitors", include_str!("../../checkpoints/visitors.sources.sha256")),
    ("ribbons", include_str!("../../checkpoints/ribbons.sources.sha256")),
    ("point-and-ring", include_str!("../../checkpoints/point-and-ring.sources.sha256")),
    ("shelf", include_str!("../../checkpoints/shelf.sources.sha256")),
];

#[derive(Deserialize)]
struct Chapter {
    chapter: String,
    revision: u32,
    entries: Vec<Entry>,
}

#[derive(Deserialize, Serialize)]
struct Entry {
    key: String,
    question: String,
    given: String,
    answer: String,
    limit: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    declaration: Option<String>,
    source: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    tags: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    weight: Option<Weight>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    handoff: Option<Handoff>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    stamp_refs: Option<Vec<String>>,
}

#[derive(Deserialize, Serialize)]
struct Handoff {
    rule: String,
    receiver: String,
    #[serde(rename = "use")]
    role: String,
    work: String,
}

#[derive(Deserialize, Serialize)]
struct Weight {
    object: String,
    measure: String,
    normalization: String,
    value: String,
}

impl Entry {
    fn render(&self, json: bool) -> Result<String, String> {
        if json {
            return serde_json::to_string_pretty(self).map_err(|error| error.to_string());
        }
        let reference = match &self.declaration {
            Some(name) => format!("{name}  ({})", self.source),
            None => format!("Source  {}", self.source),
        };
        let mut text = format!(
            "{}\n\nGiven\n{}\n\n{}\n\nScope\n{}\n\n{}",
            self.question, self.given, self.answer, self.limit, reference
        );
        if let Some(w) = &self.weight {
            text.push_str(&format!("\n\nWeight of {} under {}\n{}\n{}",
                w.object, w.measure, w.normalization, w.value));
        }
        if let Some(refs) = &self.stamp_refs {
            for reference in refs {
                text.push_str(&format!("\nProvenance reference  {reference}"));
            }
        }
        Ok(text)
    }
}

impl Chapter {
    fn list(&self) -> String {
        let mut lines = vec![format!("{} (revision {})", self.chapter, self.revision)];
        lines.extend(self.entries.iter().map(|e| format!("  {:<13} {}", e.key, e.question)));
        lines.join("\n")
    }
}

/// Read only the chapter files the participant explicitly names. A directory contributes
/// its immediate JSON chapters in filename order. Reading and hashing happen locally.
fn external_chapters(path: &std::path::Path) -> Result<Vec<(String,String)>, String> {
    let paths = if path.is_dir() {
        let mut found = Vec::new();
        for item in std::fs::read_dir(path).map_err(|e| format!("{}: {e}", path.display()))? {
            let file = item.map_err(|e| e.to_string())?.path();
            if file.is_file() && file.extension().and_then(|e| e.to_str()) == Some("json") {
                found.push(file);
            }
        }
        found.sort();
        if found.is_empty() { return Err(format!("No JSON chapters in {}", path.display())); }
        found
    } else { vec![path.to_owned()] };
    let mut out = Vec::new();
    for file in paths {
        let name = file.file_name().and_then(|s| s.to_str()).ok_or("Expected a named UTF-8 chapter")?;
        let raw = std::fs::read_to_string(&file).map_err(|e| format!("{}: {e}", file.display()))?;
        json_input::validate(raw.as_bytes()).map_err(|e| format!("{}: {e}", file.display()))?;
        out.push((name.to_owned(),raw));
    }
    Ok(out)
}

fn run(args: &[String]) -> Result<String, String> {
    if matches!(args, [flag] if flag == "--help" || flag == "-h") { return Ok(USAGE.into()); }
    if let [flag, file, earlier, keep, target, yes, rest @ ..] = args {
        if flag == "--retain-on-board" {
            return receipts::retention::run(file.as_ref(), earlier, keep, target, yes, rest);
        }
    }
    let mut args = args;
    let mut extra = Vec::new();
    while let [flag, rest @ ..] = args {
        if flag != "--index" { break; }
        let (path, remaining) = rest.split_first().ok_or("Supply a local chapter file or directory after --index")?;
        extra.extend(external_chapters(std::path::Path::new(path))?);
        args = remaining;
    }
    match args {
        [flag, key, rest @ ..] if flag == "--work" => {
            let value = worked::evaluate(key, rest)?;
            return Ok(value["answer"].as_str().ok_or("Missing worked explanation")?.to_owned());
        }
        [format, flag, key, rest @ ..] if format == "--json" && flag == "--work" => {
            return serde_json::to_string_pretty(&worked::evaluate(key, rest)?).map_err(|e| e.to_string());
        }
        _ => {}
    }
    if let Some(reply) = receipt_state::command(args) {
        return reply;
    }
    let receipt = match args {
        [command, board, question] if command == "--receipt" =>
            Some(receipts::from_file(board.as_ref(), question)),
        [command, board, question, hide, states @ ..] if command == "--receipt" && hide == "--withhold" =>
            Some(receipts::withheld(board.as_ref(), question, states)),
        [command, board, question, state] if command == "--send-receipt" =>
            Some(receipts::send(board.as_ref(), question, state)),
        [command, board, packet] if command == "--read-receipt" =>
            Some(receipts::read(board.as_ref(), packet.as_ref())),
        [command, board, packet, terms] if command == "--translate-on-board" =>
            Some(receipts::translate_on_board(board.as_ref(), packet.as_ref(), terms.as_ref())),
        [command, from, to, packet, terms] if command == "--translate-receipt" =>
            Some(receipts::translate(from.as_ref(), to.as_ref(), packet.as_ref(), terms.as_ref())),
        _ => None,
    };
    if let Some(result) = receipt {
        return serde_json::to_string_pretty(&result?).map_err(|e| e.to_string());
    }
    if let [command, rest @ ..] = args {
        if command == "--multipliers" {
            return serde_json::to_string_pretty(&multipliers::calculate(rest)?)
                .map_err(|error| error.to_string());
        }
    }
    let mut sources = CHAPTERS.to_vec();
    sources.extend(extra.iter().map(|(name,raw)| (name.as_str(),raw.as_str())));
    let (machine, change_args) = match args {
        [format, rest @ ..] if format == "--json" => (true, rest),
        _ => (false, args),
    };
    if let [flag, path, edit @ ..] = change_args {
        if flag == "--change" {
            let report = change::compare(path, edit, &sources)?;
            return if machine {
                serde_json::to_string_pretty(&report).map_err(|e| e.to_string())
            } else { Ok(report["reading"].as_str().ok_or("Missing edited reading.")?.to_owned()) };
        }
    }
    if let [flag, file] = args {
        if flag == "--consult" {
            let (_, request): (_, Value) = json_input::read(file.as_ref())?;
            let result = consult(&request, &sources)?;
            return serde_json::to_string_pretty(&result).map_err(|e| e.to_string());
        }
    }
    if let [flag, path, key] = args {
        if flag == "--record-with" {
            let path = std::path::Path::new(path);
            let manifest = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
            let name = path.file_name().and_then(|n| n.to_str()).ok_or("Expected a named manifest")?;
            let scoped = covered_sources(&sources, &manifest);
            if scoped.is_empty() {
                return Err(format!("Chosen manifest does not cover any supplied index for '{key}'."));
            }
            let text = lookup(&["--record".into(), key.clone()], &scoped).map_err(|e| {
                if e.starts_with("Unknown question") {
                    format!("Chosen manifest does not cover an entry for '{key}'.")
                } else { e }
            })?;
            let mut record: Value = serde_json::from_str(&text).map_err(|e| e.to_string())?;
            record["checkpoint"] = json!({"file": name,
                "sha256": format!("sha256:{:x}", Sha256::digest(manifest.as_bytes()))});
            return serde_json::to_string_pretty(&record).map_err(|e| e.to_string());
        }
    }
    lookup(args, &sources)
}

/// Resolve the question and its optional worked inputs as one local operation.
/// The original request travels with the result. No authority is inferred from its extra fields.
fn consult(request: &Value, sources: &[(&str, &str)]) -> Result<Value, String> {
    if request.get("profile").and_then(Value::as_str) != Some("clean-peaches.consult/1") {
        return Err("Expected a clean-peaches.consult/1 request.".into());
    }
    let question = request.get("question").and_then(Value::as_str).ok_or("Expected a question key or declaration.")?;
    let args = match request.get("checkpoint") {
        None | Some(Value::Null) => vec!["--record".into(), question.into()],
        Some(Value::String(checkpoint)) => vec!["--record-at".into(), checkpoint.clone(), question.into()],
        _ => return Err("A specified checkpoint must be named in text.".into()),
    };
    let record: Value = serde_json::from_str(&lookup(&args, sources)?).map_err(|e| e.to_string())?;
    let entry = &record["entry"];
    let key = entry["key"].as_str().ok_or("Missing resolved key")?;
    let mut result = json!({"profile":"clean-peaches.consultation/1","request":request,
        "record":record,"work_status":"not_requested"});
    let answer = match request.get("inputs") {
        None => brief_entry(&serde_json::from_value::<Entry>(entry.clone()).map_err(|e| e.to_string())?),
        Some(Value::Null) => {
            result["work_status"] = "unspecified".into();
            format!("The input for {key} is unspecified.")
        }
        Some(Value::Array(values)) => {
            if !CHAPTERS.iter().any(|(name,raw)| matches!(*name, "worked-handoffs.json" | "signed-change.json")
                && result["record"]["index_sha256"] == format!("sha256:{:x}",Sha256::digest(raw.as_bytes()))) {
                return Err(format!("No executable calculation is registered for this index and '{key}'."));
            }
            let inputs: Vec<String> = values.iter().map(|v| v.as_str().map(str::to_owned)
                .ok_or("Worked input values must be exact text.")).collect::<Result<_,_>>()?;
            let worked = worked::evaluate(key, &inputs)?;
            let mut text = worked["answer"].as_str().ok_or("Missing worked answer")?.to_owned();
            if let Some(scope) = entry["limit"].as_str() {
                text.push_str(&format!("\n{scope}"));
            }
            if let Some(use_at) = entry.get("handoff") {
                if let (Some(name),Some(role)) = (use_at["receiver"].as_str(),use_at["use"].as_str()) {
                    text.push_str(&format!("\nUse {name}. {role}"));
                }
            }
            result["work"] = worked;
            result["work_status"] = "evaluated".into();
            text
        }
        Some(_) => return Err("Supply worked inputs as an array of text, or mark them null.".into()),
    };
    let mut answer = answer;
    let trace = &request["derivation"];
    if trace["profile"] == "clean-peaches.derivation/1" {
        if let Some(contexts) = trace["earlier_context"].as_array().filter(|xs| !xs.is_empty()) {
            answer.push_str(&format!("\nEarlier terms travel with {} prior request(s). Their applicability to this observation is open.", contexts.len()));
        }
    }
    result["reading"] = answer.into();
    Ok(result)
}

fn brief_entry(entry: &Entry) -> String {
    match &entry.handoff {
        Some(h) => format!("{}\nUse {}. {}", h.rule, h.receiver, h.role),
        None => format!("{}\n{}", entry.answer, entry.limit),
    }
}

fn covered_sources<'a>(sources: &[(&'a str, &'a str)], manifest: &str) -> Vec<(&'a str, &'a str)> {
    let lines: std::collections::HashSet<_> = manifest.lines().collect();
    sources.iter().copied().filter(|(name, bytes)| {
        let line = format!("{:x}  reader/keystones/{name}", Sha256::digest(bytes.as_bytes()));
        lines.contains(line.as_str())
    }).collect()
}

fn lookup(args: &[String], sources: &[(&str, &str)]) -> Result<String, String> {
    // Resolve an explicitly chosen subject before resolving a name shared by two publishers.
    let selected;
    let sources = if let [flag, subject, _] = args {
        if flag == "--record-at" {
            let manifest = CHECKPOINTS.iter().find(|(id, _)| *id == subject)
                .ok_or_else(|| format!("Unknown checkpoint '{subject}'."))?.1;
            selected = covered_sources(sources, manifest);
            selected.as_slice()
        } else { sources }
    } else { sources };
    let chapters: Vec<Chapter> = sources.iter().map(|(name, bytes)| {
        serde_json::from_str(bytes).map_err(|error| format!("{name}: {error}"))
    }).collect::<Result<_, _>>()?;
    if let [flag, keys @ ..] = args {
        if flag == "--shelf" {
            return shelf(keys, sources, &chapters);
        }
    }
    if args.is_empty() || matches!(args, [flag] if flag == "--list") {
        return Ok(chapters.iter().map(Chapter::list).collect::<Vec<_>>().join("\n\n"));
    }
    if let [flag, query] = args {
        if flag == "--find" {
            let words = |s: &str| -> Vec<String> {
                s.split(|c: char| !c.is_alphanumeric()).filter(|w| !w.is_empty())
                    .map(str::to_lowercase).collect()
            };
            let wanted = words(query);
            if wanted.is_empty() { return Err("Give --find a word or phrase.".into()); }
            let mut hits = Vec::new();
            for chapter in &chapters {
                for entry in &chapter.entries {
                    let field = words(&format!("{} {} {} {} {} {} {}", chapter.chapter, entry.key, entry.question,
                        entry.given, entry.answer, entry.source, entry.tags.join(" ")));
                    if wanted.iter().all(|q| field.contains(q)) {
                        hits.push(format!("{}  {}  ({})", entry.key, entry.question, entry.source));
                    }
                }
            }
            return Ok(if hits.is_empty() { format!("No chapter or shelf hit for '{query}'.") }
                      else { hits.join("\n") });
        }
    }
    let (key, mode, subject) = match args {
        [key] => (key, "text", None),
        [flag, key] if flag == "--json" || flag == "--record" || flag == "--brief" => (key, flag.as_str(), None),
        [flag, subject, key] if flag == "--record-at" => (key, "--record", Some(subject.as_str())),
        _ => return Err(USAGE.into()),
    };
    let mut found = None;
    for ((name, bytes), chapter) in sources.iter().copied().zip(&chapters) {
        for (index, entry) in chapter.entries.iter().enumerate().filter(|(_, e)| &e.key == key || e.declaration.as_deref() == Some(key)) {
            if let Some((prior, _, _, previous)) = found {
                let previous: &Entry = previous;
                return Err(format!("Ambiguous question '{key}': {} in {prior} and {} in {name}. Use a question key.",
                    previous.key,entry.key));
            }
            found = Some((name, bytes, index, entry));
        }
    }
    let (name, bytes, index, entry) = found.ok_or_else(|| match subject {
        Some(selected) => format!("Checkpoint '{selected}' does not cover the exact question '{key}'."),
        None => format!("Unknown question '{key}'. Use --list to see the available questions."),
    })?;
    if mode == "--brief" {
        return Ok(brief_entry(entry));
    }
    if mode == "text" {
        return entry.render(false);
    }

    if mode == "--json" {
        let chapter: Value = serde_json::from_str(bytes).map_err(|error| error.to_string())?;
        return serde_json::to_string_pretty(&chapter["entries"][index]).map_err(|e| e.to_string());
    }
    let (mut result, mut entries) = chapter_records(name, bytes, subject)?;
    result["entry"] = entries.swap_remove(index);
    serde_json::to_string_pretty(&result).map_err(|e| e.to_string())
}

/// One header per selected chapter. Keep unrecognized chapter and entry fields,
/// including explicit nulls, exactly as in the single-record exchange.
fn chapter_records(name: &str, bytes: &str, subject: Option<&str>) -> Result<(Value, Vec<Value>), String> {
    let mut chapter: Value = serde_json::from_str(bytes).map_err(|e| e.to_string())?;
    let entries = match chapter.as_object_mut().and_then(|c| c.remove("entries")) {
        Some(Value::Array(items)) => items,
        _ => return Err(format!("{name}: expected an entries array")),
    };
    let digest = format!("{:x}", Sha256::digest(bytes.as_bytes()));
    let index_line = format!("{digest}  reader/keystones/{name}");
    let mut header = json!({
        "profile": "clean-peaches.lookup/1",
        "index": name,
        "index_sha256": format!("sha256:{digest}"),
        "chapter": chapter,
    });
    let eligible = CHECKPOINTS.iter().copied().find(|(id, manifest)| {
        (subject.is_none() || subject == Some(*id))
            && manifest.lines().any(|line| line == index_line)
    });
    if let Some((id, manifest)) = eligible {
        header["checkpoint"] = json!({
            "file": format!("checkpoints/{id}.sources.sha256"),
            "sha256": format!("sha256:{:x}", Sha256::digest(manifest.as_bytes()))
        });
    } else if let Some(selected) = subject {
        return Err(format!("Checkpoint '{selected}' does not cover the exact index '{name}'."));
    }
    Ok((header, entries))
}

/// A portable shelf is an array of normal lookup records in source order.
/// Select by exact key only. Several questions can cite the same declaration.
fn shelf(keys: &[String], sources: &[(&str, &str)], chapters: &[Chapter]) -> Result<String, String> {
    use std::collections::BTreeSet;
    let wanted: BTreeSet<&str> = keys.iter().map(String::as_str).collect();
    if wanted.len() != keys.len() {
        return Err("Supply each requested question key once.".into());
    }
    let take = |key: &str| wanted.is_empty() || wanted.contains(key);
    let mut sent = BTreeSet::new();
    let mut records = Vec::new();
    for (&(name, bytes), chapter) in sources.iter().zip(chapters) {
        if !chapter.entries.iter().any(|e| take(&e.key)) {
            continue;
        }
        let (header, entries) = chapter_records(name, bytes, None)?;
        for (entry, raw) in chapter.entries.iter().zip(entries) {
            if !take(&entry.key) {
                continue;
            }
            if entry.key.trim().is_empty() || !sent.insert(entry.key.as_str()) {
                return Err(format!("Empty or ambiguous question key '{}' in the chosen shelf.", entry.key));
            }
            let mut record = header.clone();
            record["entry"] = raw;
            records.push(record);
        }
    }
    if let Some(key) = wanted.difference(&sent).next() {
        return Err(format!("Unknown question key '{key}'. Use --list to see the available keys."));
    }
    if records.is_empty() {
        return Err("No questions in the selected shelf.".into());
    }
    serde_json::to_string(&records).map_err(|e| e.to_string())
}

fn main() -> ExitCode {
    let answer = match run(&env::args().skip(1).collect::<Vec<_>>()) {
        Ok(answer) => answer,
        Err(message) => {
            eprintln!("{message}");
            return ExitCode::from(2);
        }
    };
    match writeln!(io::stdout().lock(), "{answer}") {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) if error.kind() == io::ErrorKind::BrokenPipe => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashSet;

    #[test]
    fn entries_resolve_uniquely_in_both_views() {
        let mut seen = HashSet::new();
        for &(_, index) in CHAPTERS {
            let chapter: Chapter = serde_json::from_str(index).unwrap();
            for entry in chapter.entries {
                assert!(seen.insert(entry.key.clone()));
                let json = run(&["--json".into(), entry.key.clone()]).unwrap();
                let parsed: Entry = serde_json::from_str(&json).unwrap();
                assert_eq!(parsed.declaration, entry.declaration);
                assert!(entry.render(false).unwrap().contains(&parsed.given));
            }
        }
        assert!(run(&["missing".into()]).is_err());
    }

    #[test]
    fn exchange_keeps_ancestry_permissions_and_the_distinction_between_null_and_omission() {
        let mut chapter: Value = serde_json::from_str(CHAPTERS[2].1).unwrap();
        chapter["terms"] = json!({"local_replay": "allow"});
        chapter["entries"][0]["notes"] = Value::Null;
        chapter["entries"][0]["permissions"] = json!({"share": null});
        chapter["entries"][0].as_object_mut().unwrap().remove("stamp_refs");
        let bytes = serde_json::to_string(&chapter).unwrap();
        let sources = [("example.json", bytes.as_str())];
        let key = chapter["entries"][0]["key"].as_str().unwrap();
        let read = |flag: &str| -> Value {
            serde_json::from_str(&lookup(&[flag.into(), key.into()], &sources).unwrap()).unwrap()
        };
        let bare = read("--json");
        let record = read("--record");
        assert_eq!(bare, chapter["entries"][0]);
        assert_eq!(record["entry"], bare);
        assert_eq!(record["chapter"]["terms"], chapter["terms"]);
        assert!(record["chapter"].get("entries").is_none());
        assert_eq!(record["index"], "example.json");
        assert!(record.get("checkpoint").is_none());
        assert_eq!(record["index_sha256"], format!("sha256:{:x}", Sha256::digest(bytes.as_bytes())));
        assert!(record["entry"].get("stamp_refs").is_none());
        assert!(record["entry"].get("notes").unwrap().is_null());
    }

    #[test]
    fn shelf_matches_every_original_record_and_keeps_its_checkpoint() {
        let raw = run(&["--shelf".into()]).unwrap();
        let records: Vec<Value> = serde_json::from_str(&raw).unwrap();
        let expected: usize = CHAPTERS.iter().map(|(_, raw)| {
            serde_json::from_str::<Chapter>(raw).unwrap().entries.len()
        }).sum();
        assert_eq!(records.len(), expected);
        for r in &records {
            let key = r["entry"]["key"].as_str().unwrap();
            let one = run(&["--record".into(), key.into()]).unwrap();
            assert_eq!(r, &serde_json::from_str::<Value>(&one).unwrap(), "{key}");
        }
    }

    #[test]
    fn selecting_another_subject_remains_explicit() {
        let raw = run(&["--shelf".into(), "ring.turn".into()]).unwrap();
        let chosen = run(&["--record-at".into(), "shelf".into(), "ring.turn".into()]).unwrap();
        let shelf: Value = serde_json::from_str(&raw).unwrap();
        let record: Value = serde_json::from_str(&chosen).unwrap();
        assert_eq!(shelf[0]["entry"], record["entry"]);
        assert_eq!(shelf[0]["index_sha256"], record["index_sha256"]);
        assert_eq!(shelf[0]["checkpoint"]["file"], "checkpoints/point-and-ring.sources.sha256");
        assert_eq!(record["checkpoint"]["file"], "checkpoints/shelf.sources.sha256");
        assert_ne!(shelf[0]["checkpoint"]["sha256"], record["checkpoint"]["sha256"]);
    }

    #[test]
    fn shelf_exports_only_requested_keys_in_source_order_or_fails_whole() {
        let selected = |keys: &[&str]| {
            let mut args = vec!["--shelf".to_owned()];
            args.extend(keys.iter().map(|x| x.to_string()));
            run(&args)
        };
        let first = selected(&["ring.cost", "ring.turn"]).unwrap();
        assert_eq!(first, selected(&["ring.turn", "ring.cost"]).unwrap());
        let rows: Vec<Value> = serde_json::from_str(&first).unwrap();
        assert_eq!(rows.len(), 2);
        assert_eq!(rows[0]["entry"]["key"], "ring.turn");
        assert_eq!(rows[1]["entry"]["key"], "ring.cost");
        assert!(selected(&["ring.cost", "missing"]).is_err());
        assert!(selected(&["ring.cost", "ring.cost"]).is_err());
        assert!(selected(&["RingLab.cost"]).is_err());
    }

    #[test]
    fn shelf_preserves_external_vocabulary_without_assigning_a_release() {
        let raw = r#"{"chapter":"Custom","revision":7,"origin":null,"entries":[
            {"key":"example.one","question":"q","given":"p","answer":"a",
             "limit":"this trial","source":"Test.lean","extra":{"scale":null}},
            {"key":"example.two","question":"r","given":"p","answer":"b",
             "limit":"this trial","source":"Test.lean","note":"excluded"}]}"#;
        let args = ["--shelf".into(), "example.one".into()];
        let index = ("custom.json", raw);
        let wire = lookup(&args, &[index]).unwrap();
        assert!(!wire.contains("excluded"));
        let rows: Vec<Value> = serde_json::from_str(&wire).unwrap();
        assert_eq!(rows.len(), 1);
        assert!(rows[0].get("checkpoint").is_none());
        assert_eq!(rows[0]["entry"]["extra"], json!({"scale": null}));
        assert!(rows[0]["chapter"].get("origin").unwrap().is_null());
        assert!(lookup(&args, &[index, index]).is_err());
    }

    #[test]
    fn released_questions_name_the_manifest_for_their_exact_index() {
        for &(_, bytes) in CHAPTERS {
            let chapter: Chapter = serde_json::from_str(bytes).unwrap();
            for entry in chapter.entries {
                let value = run(&["--record".into(), entry.key.clone()]).unwrap();
                let record: Value = serde_json::from_str(&value).unwrap();
                let (name, manifest) = match record["index"].as_str().unwrap() {
                    "first-fibre.json" | "shift-volume.json" | "regular-chart.json" => CHECKPOINTS[0],
                    "content-scale.json" => CHECKPOINTS[1],
                    "unit-box.json" => CHECKPOINTS[2],
                    "ordinary-rh.json" => CHECKPOINTS[3],
                    "worked-handoffs.json" => CHECKPOINTS[4],
                    "signed-change.json" => CHECKPOINTS[5],
                    "named-receipts.json" => CHECKPOINTS[6],
                    "workshop.json" => CHECKPOINTS[7],
                    "clock-lab.json" => CHECKPOINTS[8],
                    "visitors.json" => CHECKPOINTS[9],
                    "ribbons.json" => CHECKPOINTS[10],
                    "point-and-ring.json" => CHECKPOINTS[11],
                    other => panic!("Missing first released subject for {other}"),
                };
                assert_eq!(record["checkpoint"]["file"], format!("checkpoints/{name}.sources.sha256"));
                assert_eq!(record["checkpoint"]["sha256"],
                    format!("sha256:{:x}", Sha256::digest(manifest.as_bytes())));
            }
        }
    }

    #[test]
    fn one_question_can_be_adopted_on_either_checkpoint_that_contains_it() {
        let select = |name: &str, key: &str| run(&["--record-at".into(), name.into(), key.into()]);
        let a: Value = serde_json::from_str(&select("fixed-quadric", "chart.label").unwrap()).unwrap();
        let b: Value = serde_json::from_str(&select("content-scale", "chart.label").unwrap()).unwrap();
        assert_eq!(a["index_sha256"], b["index_sha256"]);
        assert_eq!(a["entry"], b["entry"]);
        assert_ne!(a["checkpoint"]["sha256"], b["checkpoint"]["sha256"]);
        assert!(select("fixed-quadric", "content.box-scale").is_err());
        assert!(select("missing", "chart.label").is_err());
    }

    #[test]
    fn ring_questions_preserve_the_ribbons_edition() {
        let record = |args: &[&str]| -> Value {
            let text = run(&args.iter().map(|s| s.to_string()).collect::<Vec<_>>()).unwrap();
            serde_json::from_str(&text).unwrap()
        };
        for (key, declaration) in [
            ("ring.motion", "RingLab.navierStokes"),
            ("ring.turn", "RingLab.example_max"),
            ("ring.point", "RingLab.bounded_family"),
            ("ring.last", "RingLab.initial_from_last"),
        ] {
            let new = record(&["--record", key]);
            assert_eq!(new["entry"]["declaration"], declaration);
            assert_eq!(new["checkpoint"]["file"], "checkpoints/point-and-ring.sources.sha256");
            assert!(run(&["--record-at".into(), "ribbons".into(), key.into()]).is_err());
        }
        let old = record(&["--record", "ribbon.area"]);
        let adopted = record(&["--record-at", "point-and-ring", "ribbon.area"]);
        assert_eq!(old["checkpoint"]["file"], "checkpoints/ribbons.sources.sha256");
        assert_eq!(old["entry"], adopted["entry"]);
        assert_eq!(old["index_sha256"], adopted["index_sha256"]);
        assert_ne!(old["checkpoint"], adopted["checkpoint"]);
    }

    #[test]
    fn ribbons_adds_observations_without_reassigning_older_records() {
        let record = |args: &[&str]| -> Value {
            let text = run(&args.iter().map(|s| s.to_string()).collect::<Vec<_>>()).unwrap();
            serde_json::from_str(&text).unwrap()
        };
        for (key, declaration) in [
            ("ribbon.area", "PrimeRibbon.exact_bits"),
            ("ribbon.remeasure", "PrimeRibbon.Instrument.golden_test"),
            ("climb.choice", "SwitchForkProof.open_iff"),
            ("climb.visit", "SwitchForkProof.playback"),
        ] {
            let new = record(&["--record", key]);
            assert_eq!(new["entry"]["declaration"], declaration);
            assert_eq!(new["checkpoint"]["file"], "checkpoints/ribbons.sources.sha256");
            assert!(run(&["--record-at".into(), "visitors".into(), key.into()]).is_err());
        }
        let old = record(&["--record", "visitor.moving"]);
        let adopted = record(&["--record-at", "ribbons", "visitor.moving"]);
        assert_eq!(old["entry"], adopted["entry"]);
        assert_eq!(old["index_sha256"], adopted["index_sha256"]);
        assert_ne!(old["checkpoint"], adopted["checkpoint"]);
    }

    #[test]
    fn visitor_questions_preserve_the_clock_lab() {
        let record = |args: &[&str]| -> Value {
            let text = run(&args.iter().map(|s| s.to_string()).collect::<Vec<_>>()).unwrap();
            serde_json::from_str(&text).unwrap()
        };
        let moving = record(&["--record", "visitor.moving"]);
        assert_eq!(moving["entry"]["declaration"], "MovingCutProof.exact_open");
        assert_eq!(moving["checkpoint"]["file"], "checkpoints/visitors.sources.sha256");
        let older = record(&["--record", "clock.finish"]);
        let adopted = record(&["--record-at", "visitors", "clock.finish"]);
        assert_eq!(older["entry"], adopted["entry"]);
        assert_ne!(older["checkpoint"]["sha256"], adopted["checkpoint"]["sha256"]);
        assert!(run(&["--record-at".into(), "clock-lab".into(), "visitor.moving".into()]).is_err());
    }

    #[test]
    fn clock_questions_preserve_their_own_sources_and_prior_subjects() {
        let read = |args: &[&str]| run(&args.iter().map(|s| s.to_string()).collect::<Vec<_>>());
        let record = |args: &[&str]| -> Value { serde_json::from_str(&read(args).unwrap()).unwrap() };
        let new = record(&["--record", "clock.finish"]);
        assert_eq!(new["entry"]["declaration"], "EEEOEEE.round_trip");
        assert_eq!(new["entry"]["source"], "examples/clocks/EEEOEEE.lean");
        assert_eq!(new["checkpoint"]["file"], "checkpoints/clock-lab.sources.sha256");
        assert!(read(&["--record-at", "workshop", "clock.finish"]).is_err());
        let old = record(&["--record", "clock.order"]);
        let adopted = record(&["--record-at", "clock-lab", "clock.order"]);
        assert_eq!(old["entry"], adopted["entry"]);
        assert_eq!(old["index_sha256"], adopted["index_sha256"]);
        assert_ne!(old["checkpoint"], adopted["checkpoint"]);
        assert_eq!(old["checkpoint"]["file"], "checkpoints/workshop.sources.sha256");
    }

    #[test]
    fn workshop_covers_old_and_new_questions_without_relabelling_them() {
        let record = |args: &[&str]| -> Value {
            let args: Vec<String> = args.iter().map(|s| s.to_string()).collect();
            serde_json::from_str(&run(&args).unwrap()).unwrap()
        };
        let old = record(&["--record", "rh.root"]);
        let new = record(&["--record-at", "workshop", "rh.root"]);
        assert_eq!(old["entry"], new["entry"]);
        assert_ne!(old["checkpoint"], new["checkpoint"]);
        let open = record(&["--record", "layer.open"]);
        assert_eq!(open["entry"]["declaration"], "CleanPeaches.Layer.that_does_not_follow");
        assert_eq!(open["checkpoint"], new["checkpoint"]);
        assert!(run(&["--record-at".into(), "named-receipts".into(), "layer.open".into()]).is_err());
    }

    #[test]
    fn finite_multiplier_stride_and_count_agree_with_every_small_residue() {
        for q in 1_i32..=15 {
            for x in -4_i32..=4 {
                for y in -4_i32..=4 {
                    let result = multipliers::calculate(&[q.to_string(), x.to_string(), y.to_string()]).unwrap();
                    let stride: i32 = result["stride"].as_str().unwrap().parse().unwrap();
                    let accepted: Vec<_> = (0..q).filter(|a| a*x % q == 0 && a*y % q == 0).collect();
                    assert_eq!(result["count"], accepted.len().to_string());
                    assert_eq!(accepted, (0..q).step_by(stride as usize).collect::<Vec<_>>());
                }
            }
        }
    }

    #[test]
    fn the_multiplier_command_preserves_empty_and_zero_inputs_and_handles_large_moduli() {
        let calculate = |args: &[&str]| -> Value {
            let args: Vec<_> = args.iter().map(|s| (*s).to_owned()).collect();
            serde_json::from_str(&run(&args).unwrap()).unwrap()
        };
        let empty = calculate(&["--multipliers", "4"]);
        let zero = calculate(&["--multipliers", "4", "0"]);
        assert_eq!(empty["count"], "4");
        assert_eq!(empty["count"], zero["count"]);
        assert_ne!(empty["coordinates"], zero["coordinates"]);
        let q = "340282366920938463463374607431768211458";
        let large = calculate(&["--multipliers", q, "-2", "6"]);
        assert_eq!(large["count"], "2");
        assert_eq!(large["stride"], "170141183460469231731687303715884105729");
        assert!(multipliers::calculate(&["0".into()]).is_err());
        assert!(multipliers::calculate(&["4".into(), "1.5".into()]).is_err());
    }

    #[test]
    fn duplicate_keys_do_not_silently_select_an_issuer() {
        let sources = [("left.json", CHAPTERS[0].1), ("right.json", CHAPTERS[0].1)];
        for args in [vec!["row.forward".into()], vec!["--record".into(), "row.forward".into()]] {
            let error = lookup(&args, &sources).unwrap_err();
            assert!(error.contains("left.json") && error.contains("right.json"));
        }
    }

    #[test]
    fn an_external_framework_rule_can_travel_without_a_lean_declaration() {
        let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
        let dir = std::env::temp_dir().join(format!("peaches-index-{}-{nonce}", std::process::id()));
        std::fs::create_dir(&dir).unwrap();
        let mut chapter: Value = serde_json::from_str(CHAPTERS[0].1).unwrap();
        let mut entry = chapter["entries"][0].clone();
        entry["key"] = json!("external.floor");
        entry["kind"] = json!("framework_rule");
        entry.as_object_mut().unwrap().remove("declaration");
        chapter["entries"] = json!([entry]);
        let raw = serde_json::to_string(&chapter).unwrap();
        let file = dir.join("floor.json");
        let manifest = dir.join("subject.sha256");
        std::fs::write(&file, &raw).unwrap();
        let prefix = vec!["--index".into(), dir.to_str().unwrap().into()];
        let query = |tail: &[&str]| {
            let mut args = prefix.clone();
            args.extend(tail.iter().map(|s| (*s).to_owned()));
            run(&args)
        };
        let record: Value = serde_json::from_str(&query(&["--record","external.floor"]).unwrap()).unwrap();
        assert!(record.get("checkpoint").is_none());
        assert!(record["entry"].get("declaration").is_none());
        assert_eq!(record["entry"]["kind"], "framework_rule");
        assert!(query(&["external.floor"]).unwrap().contains("Source  "));
        std::fs::write(&manifest, format!("{:x}  reader/keystones/floor.json\n",Sha256::digest(raw.as_bytes()))).unwrap();
        let bound = query(&["--record-with",manifest.to_str().unwrap(),"external.floor"]).unwrap();
        assert_eq!(serde_json::from_str::<Value>(&bound).unwrap()["checkpoint"]["file"], "subject.sha256");
        assert!(query(&["--record-with",manifest.to_str().unwrap(),"rh.root"]).is_err());
        std::fs::remove_file(file).unwrap();
        std::fs::remove_file(manifest).unwrap();
        std::fs::remove_dir(dir).unwrap();
    }

    #[test]
    fn inner_and_outer_queries_return_their_respective_theorems() {
        for (key, theorem) in [("fibre.slice", "fibreMass_shift"), ("fibre.total", "totalMass_shift")] {
            let output = run(&["--json".into(), key.into()]).unwrap();
            let answer: Entry = serde_json::from_str(&output).unwrap();
            assert_eq!(answer.declaration, Some(format!("CleanPeaches.Quadric.ChartData.{theorem}")));
        }
    }

    #[test]
    fn weights_keep_their_measure_when_provenance_references_change() {
        let json = run(&["--json".into(), "volume.shifts".into()]).unwrap();
        let mut entry: Entry = serde_json::from_str(&json).unwrap();
        assert!(entry.stamp_refs.as_ref().unwrap().is_empty());
        let initial_weight = serde_json::to_value(&entry.weight).unwrap();
        let refs = vec![String::from("left fixture reference"), String::from("right fixture reference")];
        entry.stamp_refs = Some(refs.clone());
        let decoded: Entry = serde_json::from_str(&entry.render(true).unwrap()).unwrap();
        assert_eq!(decoded.stamp_refs, Some(refs));
        assert_eq!(serde_json::to_value(decoded.weight).unwrap(), initial_weight);
    }
}
