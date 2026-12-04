mod book;
mod lean;
mod source;
mod wire;

use lean::Fields;
use serde::Deserialize;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use source::Source;
use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs,
    io::{self, Read, Write},
    path::{Path, PathBuf},
    process::ExitCode,
};

const HELP:&str="peaches-core inspect|replay REQUEST [--json] [--root DIR] [--expect RESULT] [--agent STAMP] [--grant STAMP | --grant-ref REF] [--observed STAMP]\nUse - for a UTF-8 request on stdin. Optional Book evidence uses peaches-check or the executable in PEACHES_CHECKER.";

pub fn digest(data: &[u8]) -> String {
    format!("sha256:{:x}", Sha256::digest(data))
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    profile: String,
    subject: String,
    claim: String,
    inputs: BTreeMap<String, String>,
}

#[derive(Default)]
struct Options {
    command: String,
    request: String,
    root: PathBuf,
    json: bool,
    expected: Option<PathBuf>,
    grant: Option<PathBuf>,
    private_ref: Option<String>,
    agent: Option<PathBuf>,
    observed: Option<PathBuf>,
}

fn options(args: &[String]) -> Result<Options, String> {
    let [command, request, rest @ ..] = args else {
        return Err(HELP.into());
    };
    if !matches!(command.as_str(), "inspect" | "replay") {
        return Err(HELP.into());
    }
    let mut o = Options {
        command: command.clone(),
        request: request.clone(),
        root: ".".into(),
        ..Default::default()
    };
    let mut seen = BTreeSet::new();
    let mut it = rest.iter();
    while let Some(flag) = it.next() {
        if !seen.insert(flag) {
            return Err(format!("Repeated flag: {flag}"));
        }
        if flag == "--json" {
            o.json = true;
            continue;
        }
        let val = it
            .next()
            .ok_or_else(|| format!("Missing value after {flag}."))?;
        match flag.as_str() {
            "--root" => o.root = val.into(),
            "--expect" => o.expected = Some(val.into()),
            "--grant" => o.grant = Some(val.into()),
            "--grant-ref" => o.private_ref = Some(val.clone()),
            "--agent" => o.agent = Some(val.into()),
            "--observed" => o.observed = Some(val.into()),
            _ => return Err(HELP.into()),
        }
    }
    if o.expected.is_some() && command != "replay" {
        return Err("Use replay to check a received result.".into());
    }
    if o.grant.is_some() && o.private_ref.is_some() {
        return Err("Select a grant envelope or an unavailable reference.".into());
    }
    Ok(o)
}

fn request_bytes(path: &str) -> Result<Vec<u8>, String> {
    if path == "-" {
        let mut bytes = Vec::new();
        io::stdin()
            .lock()
            .read_to_end(&mut bytes)
            .map_err(|e| e.to_string())?;
        Ok(bytes)
    } else {
        fs::read(path).map_err(|e| format!("{path}: {e}"))
    }
}

fn result_digest(
    subject: &str,
    claim: &str,
    request: &str,
    math: &Value,
) -> Result<String, String> {
    let bytes = serde_json::to_vec(&json!([
        "clean-peaches.result/1",
        subject,
        claim,
        request,
        math
    ]))
    .map_err(|e| e.to_string())?;
    Ok(digest(&bytes))
}

fn previous(
    path: &Path,
    request: &Request,
    hash: &str,
    entry: &source::Entry,
) -> Result<(Fields, Value, String), String> {
    let raw = fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let report: Value = wire::parse(&raw).map_err(|e| e.to_string())?;
    let o = &report["observation"];
    let m = &report["math"];
    if report["profile"] != "clean-peaches.report/1"
        || report["operation"] != "replay"
        || o["profile"] != "clean-peaches.observation/1"
        || o["operation"] != "replay"
        || o["request_sha256"] != hash
        || o["subject"] != request.subject
        || o["claim"] != request.claim
        || report["request_sha256"] != hash
        || report["subject"] != request.subject
        || report["claim"] != request.claim
        || report["inputs"] != json!(request.inputs)
        || report["question"] != entry.question
        || report["given"] != entry.given
        || report["use_at"] != entry.use_at
        || report["scope"] != entry.scope
        || !matches!(
            m["status"].as_str(),
            Some("checked_instance" | "checked_implication" | "checked_theorem")
        )
        || o["result_sha256"] != result_digest(&request.subject, &request.claim, hash, m)?
    {
        return Err(
            "Received result has a different request, claim, source or result digest.".into(),
        );
    }
    let fields: Fields = serde_json::from_value(m["fields"].clone()).map_err(|e| e.to_string())?;
    Ok((fields, m.clone(), digest(&raw)))
}

fn run(o: &Options) -> Result<Value, String> {
    let raw = request_bytes(&o.request)?;
    let req: Request = wire::parse(&raw).map_err(|e| format!("Invalid request: {e}"))?;
    let source = Source::open(&o.root)?;
    if req.profile != "clean-peaches.request/1" || req.subject != source.subject {
        return Err("Request profile or source digest differs.".into());
    }
    let entry = source
        .entries
        .get(&req.claim)
        .ok_or("Unknown declaration in the selected source.")?;
    if entry.inputs.iter().collect::<BTreeSet<_>>() != req.inputs.keys().collect() {
        return Err(format!(
            "Expected the named inputs: {}.",
            entry.inputs.join(", ")
        ));
    }
    let input: Fields = entry
        .inputs
        .iter()
        .map(|name| (name.clone(), req.inputs[name].clone()))
        .collect();
    let hash = digest(&raw);
    let received = o
        .expected
        .as_ref()
        .map(|path| previous(path, &req, &hash, entry))
        .transpose()?;
    let math = match (entry.scope.as_str(), o.command.as_str()) {
        ("open", _) if received.is_some() => {
            return Err("This release has no unconditional RH result to verify.".into())
        }
        ("open", _) => json!({"status":"open"}),
        ("instance" | "implication" | "theorem", "inspect") => json!({"status":"inspected"}),
        ("instance" | "implication" | "theorem", "replay") => {
            let m = lean::replay(
                &source,
                &req.claim,
                entry,
                &input,
                received.as_ref().map(|(fields, _, _)| fields),
            )?;
            if received.as_ref().is_some_and(|(_, old, _)| *old != m) {
                return Err("The independently checked mathematical record differs.".into());
            }
            m
        }
        _ => return Err("Unknown claim scope or operation.".into()),
    };
    let checker = env::var("PEACHES_CHECKER").unwrap_or_else(|_| "peaches-check".into());
    let evidence = book::Evidence::read(
        &raw,
        o.agent.as_deref(),
        o.grant.as_deref(),
        o.private_ref.as_deref(),
        &checker,
    );
    let observation = if math["fields"].is_array() {
        let exe = env::current_exe()
            .and_then(fs::read)
            .map_err(|e| e.to_string())?;
        json!({"profile":"clean-peaches.observation/1","operation":"replay","request_sha256":hash,
               "subject":source.subject,"claim":req.claim,"result_sha256":result_digest(&source.subject,&req.claim,&hash,&math)?,
               "executor_sha256":digest(&exe),"lean":math["lean"],
               "evidence":{"grant":evidence.grant,"agent":evidence.agent}})
    } else {
        Value::Null
    };
    let observed = o.observed.as_ref().map(|path| {
        book::observed(
            path,
            &checker,
            &observation,
            &source.subject,
            &req.claim,
            &hash,
        )
    });
    Ok(
        json!({"profile":"clean-peaches.report/1","operation":o.command,"request_sha256":hash,
        "subject":source.subject,"claim":req.claim,"inputs":req.inputs,"question":entry.question,
        "given":entry.given,"use_at":entry.use_at,"scope":entry.scope,"math":math,
        "authority":evidence.json(),"observation":observation,"presented_observation":observed,
        "compared_math_report":received.as_ref().map(|(_,_,hash)|hash)}),
    )
}

fn human(report: &Value) -> Result<String, String> {
    let word = |v: &Value| v.as_str().unwrap_or("").to_string();
    let mut lines = vec![word(&report["question"]), word(&report["given"])];
    if let Some(inputs) = report["inputs"].as_object() {
        for (k, v) in inputs {
            lines.push(format!("{k} = {}", word(v)));
        }
    }
    lines.push(format!("Mathematics: {}", word(&report["math"]["status"])));
    if let Some(fields) = report["math"].get("fields") {
        for (k, v) in serde_json::from_value::<Fields>(fields.clone()).map_err(|e| e.to_string())? {
            lines.push(format!("{k}: {v}"))
        }
    }
    lines.push(word(&report["use_at"]));
    lines.push(format!("Declaration: {}", word(&report["claim"])));
    lines.push(format!(
        "Grant for replay: {}. For publishing notes: {}.",
        word(&report["authority"]["replay"]).replace('_', " "),
        word(&report["authority"]["publish_notes"]).replace('_', " ")
    ));
    lines.push(format!(
        "Agent evidence: {}. Grant evidence: {}. Enforcement belongs to the host.",
        word(&report["authority"]["agent"]["status"]).replace('_', " "),
        word(&report["authority"]["grant"]["status"]).replace('_', " ")
    ));
    if let Some(v) = report["presented_observation"]["status"].as_str() {
        lines.push(format!("Previous observation: {}.", v.replace('_', " ")))
    }
    if let Some(issuer) = report["authority"]["grant"]["issuer_key"].as_str() {
        lines.push(format!(
            "Grant issuer key: {issuer}. Human identity and standing require separate evidence."
        ));
    }
    if let Some(r) = report["authority"]["grant"]["reference"].as_str() {
        lines.push(format!("Unavailable grant reference: {r}"));
    }
    if let Some(hash) = report["compared_math_report"].as_str() {
        lines.push(format!("Reproduced the mathematical fields in {hash}."));
    }
    Ok(lines.join("\n"))
}

fn main() -> ExitCode {
    let args: Vec<_> = env::args().skip(1).collect();
    if args.is_empty() || args == ["--help"] {
        println!("{HELP}");
        return ExitCode::SUCCESS;
    }
    let result = options(&args).and_then(|o| {
        let r = run(&o)?;
        if o.json {
            serde_json::to_string_pretty(&r).map_err(|e| e.to_string())
        } else {
            human(&r)
        }
    });
    match result {
        Ok(text) => match writeln!(io::stdout().lock(), "{text}") {
            Ok(()) => ExitCode::SUCCESS,
            Err(e) if e.kind() == io::ErrorKind::BrokenPipe => ExitCode::SUCCESS,
            Err(e) => {
                eprintln!("{e}");
                ExitCode::FAILURE
            }
        },
        Err(e) => {
            eprintln!("{e}");
            ExitCode::from(2)
        }
    }
}
