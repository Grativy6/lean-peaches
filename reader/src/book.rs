//! Interpret two small application declarations after the selected Book Floor
//! checker has validated the original envelope. The host retains enforcement.
use crate::{digest, wire};
use base64::{engine::general_purpose::URL_SAFE_NO_PAD, Engine};
use serde::Deserialize;
use serde_json::{json, Value};
use std::{
    fs,
    io::Write,
    path::Path,
    process::{Command, Stdio},
};

struct Stamp {
    issuer: String,
    id: String,
    file: String,
    declaration: Vec<u8>,
}

fn read_stamp(path: &Path, checker: &str) -> Result<Stamp, Value> {
    let raw = fs::read(path)
        .map_err(|e| json!({"status":"evidence_unavailable","detail":e.to_string()}))?;
    let hash = digest(&raw);
    let issue = |status: &str| json!({"status":status,"envelope":hash});
    let mut c = Command::new(checker)
        .args(["stamp", "-"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|_| issue("checker_unavailable"))?;
    let sent = c
        .stdin
        .take()
        .ok_or_else(|| issue("checker_unavailable"))?
        .write_all(&raw);
    let out = c
        .wait_with_output()
        .map_err(|_| issue("checker_unavailable"))?;
    let r: Value = wire::parse(&out.stdout).map_err(|_| issue("checker_error"))?;
    if r["status"] != "VALID_FLOOR_STRUCTURE_AND_SIGNATURE" || !out.status.success() {
        return Err(issue(if r["status"] == "INVALID_FLOOR_STAMP" {
            "invalid_stamp"
        } else {
            "checker_error"
        }));
    }
    sent.map_err(|_| issue("checker_error"))?;
    let envelope: Value = wire::parse(&raw).map_err(|_| issue("invalid_envelope"))?;
    let text = |v: &Value| {
        v.as_str()
            .map(str::to_owned)
            .ok_or_else(|| issue("checker_error"))
    };
    if envelope["declaration"]["media_type"] != "application/json" {
        return Err(issue("unsupported_declaration"));
    }
    let declaration = URL_SAFE_NO_PAD
        .decode(text(&envelope["declaration"]["bytes"])?)
        .map_err(|_| issue("invalid_envelope"))?;
    Ok(Stamp {
        issuer: text(&r["issuer_id"])?,
        id: text(&r["stamp_id"])?,
        file: hash,
        declaration,
    })
}

fn report(s: &Stamp, status: &str) -> Value {
    json!({"status":status,"issuer_key":s.issuer,"stamp_id":s.id,"envelope":s.file})
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Grant {
    profile: String,
    agent: String,
    request_sha256: String,
    uses: Vec<String>,
}

pub struct Evidence {
    pub agent: Value,
    pub grant: Value,
    pub replay: &'static str,
    pub notes: &'static str,
}

impl Evidence {
    pub fn read(
        bytes: &[u8],
        agent_path: Option<&Path>,
        grant_path: Option<&Path>,
        private_ref: Option<&str>,
        checker: &str,
    ) -> Self {
        let mut result = Self {
            agent: json!({"status":"no_agent_signature_shown"}),
            grant: json!({"status":"no_public_grant_shown"}),
            replay: "no_public_grant_shown",
            notes: "no_public_grant_shown",
        };
        if let Some(reference) = private_ref {
            result.grant = json!({"status":"referenced_unavailable","reference":reference});
            result.replay = "referenced_unavailable";
            result.notes = "referenced_unavailable";
        }
        let mut actor = None;
        if let Some(path) = agent_path {
            result.agent = match read_stamp(path, checker) {
                Err(info) => info,
                Ok(s) if s.declaration == bytes => {
                    actor = Some(s.issuer.clone());
                    report(&s, "signed_exact_request")
                }
                Ok(s) => report(&s, "different_request"),
            };
        }
        if let Some(path) = grant_path {
            let s = match read_stamp(path, checker) {
                Ok(s) => s,
                Err(info) => {
                    result.grant = info;
                    result.replay = "grant_unverified";
                    result.notes = "grant_unverified";
                    return result;
                }
            };
            let g = match wire::parse::<Grant>(&s.declaration) {
                Ok(g) if g.profile == "clean-peaches.grant/1" => g,
                _ => {
                    result.grant = report(&s, "unsupported_grant");
                    result.replay = "scope_unresolved";
                    result.notes = "scope_unresolved";
                    return result;
                }
            };
            result.grant = report(&s, "signed_declaration");
            result.grant["named_agent"] = json!(g.agent);
            result.grant["request_sha256"] = json!(g.request_sha256);
            result.grant["uses"] = json!(g.uses);
            let status = |use_name: &str| {
                if g.request_sha256 != digest(bytes) || !g.uses.iter().any(|v| v == use_name) {
                    "outside_presented_scope"
                } else if actor.is_none() {
                    "agent_link_unresolved"
                } else if actor.as_deref() != Some(g.agent.as_str()) {
                    "different_agent"
                } else {
                    "within_presented_scope"
                }
            };
            result.replay = status("replay");
            result.notes = status("publish-notes");
        }
        result
    }

    pub fn json(&self) -> Value {
        json!({"agent":self.agent,"grant":self.grant,"replay":self.replay,"publish_notes":self.notes,
            "agent_evidence_scope":"signature_over_the_exact_request",
            "current_invoker_identity":"host_observation_required",
            "key_identity_and_standing":"external_evidence_required","enforcement":"host"})
    }
}

pub fn observed(
    path: &Path,
    checker: &str,
    local: &Value,
    subject: &str,
    claim: &str,
    request: &str,
) -> Value {
    let s = match read_stamp(path, checker) {
        Ok(s) => s,
        Err(info) => return info,
    };
    let prior: Value = match wire::parse(&s.declaration) {
        Ok(v) => v,
        Err(_) => return report(&s, "unsupported_observation"),
    };
    let valid_digest = |v: &Value| {
        v.as_str()
            .and_then(|s| s.strip_prefix("sha256:"))
            .is_some_and(|s| s.len() == 64 && s.bytes().all(|c| b"0123456789abcdef".contains(&c)))
    };
    if prior["profile"] != "clean-peaches.observation/1"
        || prior["operation"] != "replay"
        || ![
            "executor_sha256",
            "result_sha256",
            "request_sha256",
            "subject",
        ]
        .iter()
        .all(|key| valid_digest(&prior[*key]))
        || !prior["claim"].as_str().is_some_and(|s| !s.is_empty())
        || !prior["lean"].as_str().is_some_and(|s| !s.is_empty())
        || !prior["evidence"]["grant"].is_object()
        || !prior["evidence"]["agent"].is_object()
    {
        return report(&s, "unsupported_observation");
    }
    let same_request = prior["subject"] == subject
        && prior["claim"] == claim
        && prior["request_sha256"] == request;
    let mut output = report(
        &s,
        if !same_request {
            "different_request_or_subject"
        } else if !local.is_object() {
            "signed_observation_only"
        } else if local["result_sha256"] == prior["result_sha256"] {
            "mathematics_reproduced"
        } else {
            "different_mathematical_observation"
        },
    );
    output["issuer_declared"] = prior;
    if local.is_object() {
        output["same_presented_evidence"] =
            json!(local["evidence"] == output["issuer_declared"]["evidence"]);
    }
    output
}
