use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::io::Write;
use std::process::{Command, Output, Stdio};

fn invoke(args: &[&str], input: &[u8]) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_clean-peaches-reader"))
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(input).unwrap();
    child.wait_with_output().unwrap()
}

fn ok(args: &[&str], bytes: &[u8]) -> Value {
    let out = invoke(args, bytes);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    serde_json::from_slice(&out.stdout).unwrap()
}

fn ticket(key: &str, args: &[&str]) -> Value {
    json!({"profile":"clean-peaches.consult/1","checkpoint":"changes","question":key,"inputs":args})
}

fn changed(request: &Value, edit: &[&str]) -> Value {
    let bytes = serde_json::to_vec(request).unwrap();
    let args = [&["--json", "--change", "-"][..], edit].concat();
    let report = ok(&args, &bytes);
    assert_eq!(report["before"]["request"], *request);
    assert_eq!(
        report["parent_request_sha256"],
        format!("sha256:{:x}", Sha256::digest(&bytes))
    );
    let replay = ok(
        &["--consult", "-"],
        &serde_json::to_vec(&report["after"]["request"]).unwrap(),
    );
    assert_eq!(report["after"]["work"], replay["work"]);
    assert_eq!(report["record"], replay["record"]);
    report
}

#[test]
fn a_changed_request_names_the_original_and_keeps_prior_terms_on_it() {
    let mut req = ticket(
        "CleanPeaches.IntegerRow.returns_iff",
        &["2", "7", "-1", "11"],
    );
    req["checkpoint"] = "handoff".into();
    req["authorization"] = json!({"share":null});
    req["unresolved"] = json!(["Which jig was used?"]);
    let a = changed(&req, &["coordinate", "2", "10"]);
    assert_eq!(a["before"]["work"]["reading"], "3");
    assert_eq!(a["after"]["work"]["reading"], "4");
    assert_eq!(a["witness"]["reading_change"], "1");
    assert_eq!(a["witness"]["fixed_factor"], "-1");
    assert_eq!(
        a["prior_fields_to_review"],
        json!(["authorization", "unresolved"])
    );
    assert!(a["after"]["request"].get("authorization").is_none());
    assert_ne!(
        a["implementation"]["sha256"],
        a["record"]["checkpoint"]["sha256"]
    );
    let b = changed(&a["after"]["request"], &["coefficient", "2", "1"]);
    assert_eq!(
        b["before"]["request"]["derivation"]["parent_request_sha256"],
        a["parent_request_sha256"]
    );
    assert_eq!(b["after"]["work"]["reading"], "24");
    assert_eq!(b["witness"]["fixed_factor"], "10");
    let carried = &b["after"]["request"]["derivation"]["earlier_context"];
    assert_eq!(carried.as_array().unwrap().len(), 1);
    assert_eq!(carried[0]["fields"]["authorization"], req["authorization"]);
    assert_eq!(carried[0]["request_sha256"], a["parent_request_sha256"]);
    assert_eq!(a["after"]["request"]["derivation"]["edit"], a["edit"]);
}

#[test]
fn receiver_moves_the_address_and_can_supply_or_withdraw_a_real_zero() {
    let original = ticket("fibre.address", &["new", "4", "2", "3=5"]);
    let measured = changed(&original, &["measure", "+02", "0"]);
    assert!(measured["before"]["work"]["mass"].is_null());
    assert_eq!(measured["after"]["work"]["mass"], "0");
    let same = changed(&measured["after"]["request"], &["measure", "2", "0/7"]);
    assert_eq!(same["after"]["work"], measured["after"]["work"]);
    let bytes = serde_json::to_vec(&same["after"]["request"]).unwrap();
    assert!(!invoke(&["--change", "-", "measure", "2", "9"], &bytes)
        .status
        .success());
    let replaced = changed(&measured["after"]["request"], &["remeasure", "2", "11/2"]);
    assert_eq!(replaced["after"]["work"]["mass"], "11/2");
    let moved = changed(&replaced["after"]["request"], &["shift", "1"]);
    assert_eq!(moved["after"]["work"]["old_address"], "3");
    assert_eq!(moved["after"]["work"]["mass"], "5");
    let unmeasured = changed(&moved["after"]["request"], &["unmeasure", "+3"]);
    assert!(unmeasured["after"]["work"]["mass"].is_null());
    let switched = changed(&unmeasured["after"]["request"], &["old-address", "2"]);
    assert_eq!(switched["after"]["work"]["new_address"], "3");
    assert_eq!(switched["after"]["work"]["mass"], "11/2");
}

#[test]
fn one_numerical_value_can_carry_two_different_hypotheses() {
    let original = ticket("box.scale-reading", &["4", "2", "6"]);
    let bound = changed(&original, &["at-most", "6"]);
    assert_eq!(bound["before"]["work"]["integral"], "48");
    assert_eq!(bound["after"]["work"]["upper_bound"], "48");
    assert!(bound["after"]["work"].get("integral").is_none());
    let exact = changed(&bound["after"]["request"], &["exact", "5"]);
    assert_eq!(exact["after"]["work"]["integral"], "40");
    assert!(exact["reading"]
        .as_str()
        .unwrap()
        .contains("newly supplied"));
    let revised = changed(
        &ticket("ideal.allowance", &["3", "2"]),
        &["coordinates", "3"],
    );
    assert_eq!(revised["before"]["work"]["allowance"], "1/3");
    assert_eq!(revised["after"]["work"]["allowance"], "1/9");
}

#[test]
fn hidden_coefficients_can_be_unique_impossible_or_fully_undetermined() {
    let huge = "1111111111111111111111111111111111111111111111111111111";
    let base = ticket("row.slope", &["0", "1", huge]);
    let big = ok(&["--consult", "-"], &serde_json::to_vec(&base).unwrap());
    assert_eq!(big["work"]["coefficient"], huge);
    for (old, d, new, kind, coefficient) in [
        ("3", "-6", "15", "one", Some("-2")),
        ("3", "-6", "6", "none", None),
        ("3", "0", "3", "any", None),
        ("3", "0", "4", "none", None),
        ("3", "7", "3", "one", Some("0")),
    ] {
        let r = ok(&["--json", "--work", "row.slope", old, d, new], b"");
        assert_eq!(r["compatible_coefficients"], kind);
        assert_eq!(r["coefficient"].as_str(), coefficient);
    }
    let same = changed(
        &ticket("row.slope", &["3", "0", "3"]),
        &["displacement", "-1"],
    );
    assert_eq!(same["after"]["work"]["coefficient"], "0");
    for (req, edits) in [
        (ticket("row.bundles", &[]), vec!["coordinate", "1", "4"]),
        (
            ticket("row.bundles", &["2", "8"]),
            vec!["coordinate", "0", "4"],
        ),
        (
            ticket("fibre.address", &["new", "1", "0"]),
            vec!["remeasure", "0", "4"],
        ),
        (
            ticket("box.scale-reading", &["2", "1", "5"]),
            vec!["factor", "0"],
        ),
        (
            ticket("ideal.allowance", &["2", "3"]),
            vec!["coordinates", "0"],
        ),
    ] {
        assert!(!invoke(
            &[&["--change", "-"][..], &edits].concat(),
            &serde_json::to_vec(&req).unwrap()
        )
        .status
        .success());
    }
}
