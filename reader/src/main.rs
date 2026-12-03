mod multipliers;

use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{env, io::{self, Write}, process::ExitCode};

const CHAPTERS: &[(&str, &str)] = &[
    ("first-fibre.json", include_str!("../keystones/first-fibre.json")),
    ("shift-volume.json", include_str!("../keystones/shift-volume.json")),
    ("regular-chart.json", include_str!("../keystones/regular-chart.json")),
    ("content-scale.json", include_str!("../keystones/content-scale.json")),
    ("unit-box.json", include_str!("../keystones/unit-box.json")),
    ("ordinary-rh.json", include_str!("../keystones/ordinary-rh.json")),
];

// An unchanged record keeps its first released subject. A pair can choose another
// checkpoint explicitly when that checkpoint also commits to the same index bytes.
const CHECKPOINTS: &[(&str, &str)] = &[
    ("fixed-quadric", include_str!("../../checkpoints/fixed-quadric.sources.sha256")),
    ("content-scale", include_str!("../../checkpoints/content-scale.sources.sha256")),
    ("unit-box", include_str!("../../checkpoints/unit-box.sources.sha256")),
    ("ordinary-rh", include_str!("../../checkpoints/ordinary-rh.sources.sha256")),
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
    declaration: String,
    source: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    weight: Option<Weight>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    stamp_refs: Option<Vec<String>>,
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
        let mut text = format!(
            "{}\n\nGiven\n{}\n\n{}\n\nScope\n{}\n\n{}  ({})",
            self.question, self.given, self.answer, self.limit, self.declaration, self.source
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

fn run(args: &[String]) -> Result<String, String> {
    if let [command, rest @ ..] = args {
        if command == "--multipliers" {
            return serde_json::to_string_pretty(&multipliers::calculate(rest)?)
                .map_err(|error| error.to_string());
        }
    }
    lookup(args, CHAPTERS)
}

fn lookup(args: &[String], sources: &[(&str, &str)]) -> Result<String, String> {
    let chapters: Vec<Chapter> = sources.iter().map(|(_, bytes)| serde_json::from_str(bytes))
        .collect::<Result<_, _>>().map_err(|error| error.to_string())?;
    if args.is_empty() || matches!(args, [flag] if flag == "--list") {
        return Ok(chapters.iter().map(Chapter::list).collect::<Vec<_>>().join("\n\n"));
    }
    let (key, mode, subject) = match args {
        [key] => (key, "text", None),
        [flag, key] if flag == "--json" || flag == "--record" => (key, flag.as_str(), None),
        [flag, subject, key] if flag == "--record-at" => (key, "--record", Some(subject.as_str())),
        _ => return Err("Usage: clean-peaches-reader [--list | [--json | --record] QUESTION | --record-at CHECKPOINT QUESTION | --multipliers MODULUS [COORDINATE ...]]".into()),
    };
    let mut found = None;
    for ((name, bytes), chapter) in sources.iter().copied().zip(&chapters) {
        for (index, entry) in chapter.entries.iter().enumerate().filter(|(_, e)| &e.key == key) {
            if let Some((prior, _, _, _)) = found {
                return Err(format!("Ambiguous question '{key}' in {prior} and {name}."));
            }
            found = Some((name, bytes, index, entry));
        }
    }
    let (name, bytes, index, entry) = found
        .ok_or_else(|| format!("Unknown question '{key}'. Use --list to see the available questions."))?;
    if mode == "text" {
        return entry.render(false);
    }

    // The human view knows a few fields. Exchange the original entry, including explicit nulls
    // and fields a future participant introduces. The digest covers the complete source index.
    let mut chapter: Value = serde_json::from_str(bytes).map_err(|error| error.to_string())?;
    let entry = chapter["entries"][index].take();
    chapter.as_object_mut().ok_or("Expected a chapter object")?.remove("entries");
    let result = if mode == "--json" { entry } else {
        let digest = format!("{:x}", Sha256::digest(bytes.as_bytes()));
        let index_line = format!("{digest}  reader/keystones/{name}");
        let mut record = json!({
            "profile": "clean-peaches.lookup/1",
            "index": name,
            "index_sha256": format!("sha256:{digest}"),
            "chapter": chapter,
            "entry": entry
        });
        let eligible = CHECKPOINTS.iter().copied().find(|(name, manifest)| {
            (subject.is_none() || subject == Some(*name))
                && manifest.lines().any(|line| line == index_line)
        });
        if let Some((name, manifest)) = eligible {
            record["checkpoint"] = json!({
                "file": format!("checkpoints/{name}.sources.sha256"),
                "sha256": format!("sha256:{:x}", Sha256::digest(manifest.as_bytes()))
            });
        } else if let Some(selected) = subject {
            return Err(format!("Checkpoint '{selected}' does not cover the exact index '{name}'."));
        }
        record
    };
    serde_json::to_string_pretty(&result).map_err(|error| error.to_string())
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
    fn inner_and_outer_queries_return_their_respective_theorems() {
        for (key, theorem) in [("fibre.slice", "fibreMass_shift"), ("fibre.total", "totalMass_shift")] {
            let output = run(&["--json".into(), key.into()]).unwrap();
            let answer: Entry = serde_json::from_str(&output).unwrap();
            assert_eq!(answer.declaration, format!("CleanPeaches.Quadric.ChartData.{theorem}"));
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
