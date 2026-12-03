use serde::{Deserialize, Serialize};
use std::{env, io::{self, Write}, process::ExitCode};

const CHAPTERS: [&str; 2] = [
    include_str!("../keystones/first-fibre.json"),
    include_str!("../keystones/shift-volume.json"),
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
    let chapters: Vec<Chapter> = CHAPTERS.iter().map(|s| serde_json::from_str(s))
        .collect::<Result<_, _>>().map_err(|error| error.to_string())?;
    if args.is_empty() || matches!(args, [flag] if flag == "--list") {
        return Ok(chapters.iter().map(Chapter::list).collect::<Vec<_>>().join("\n\n"));
    }
    let (key, json) = match args {
        [key] => (key, false),
        [flag, key] if flag == "--json" => (key, true),
        _ => return Err("Usage: clean-peaches-reader [--list | [--json] QUESTION]".to_owned()),
    };
    chapters.iter().flat_map(|c| &c.entries).find(|entry| &entry.key == key)
        .ok_or_else(|| format!("Unknown question '{key}'. Use --list to see the available questions."))?
        .render(json)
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
        for index in CHAPTERS {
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
