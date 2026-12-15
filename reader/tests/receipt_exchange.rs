use serde_json::{json, Value};
use std::path::Path;
use std::process::{Command, Output};
use std::time::{SystemTime, UNIX_EPOCH};

fn run(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_clean-peaches-reader"))
        .args(args)
        .output()
        .unwrap()
}

fn ok(args: &[&str]) -> Value {
    let output = run(args);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    serde_json::from_slice(&output.stdout).unwrap()
}

fn json_file(path: &Path, value: &Value) {
    std::fs::write(path, serde_json::to_vec_pretty(value).unwrap()).unwrap();
}

#[test]
fn changed_vocabularies_bind_each_message_to_its_decoder() {
    // Cargo runs integration tests from the current package root even when two
    // checkouts share a target directory. The compiled-in path can name an old checkout.
    let examples = std::env::current_dir().unwrap().join("../examples/receipts");
    let left = examples.join("left.json");
    let right = examples.join("right.json");
    let vocabulary = examples.join("vocabulary.json");
    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let dir = std::env::temp_dir().join(format!(
        "peaches-receipt-test-{}-{nonce}",
        std::process::id()
    ));
    std::fs::create_dir(&dir).unwrap();
    let packet = dir.join("packet.json");
    let translated = dir.join("translated.json");
    let custom = dir.join("chosen.json");
    let left = left.to_str().unwrap();
    let right = right.to_str().unwrap();
    let vocab = vocabulary.to_str().unwrap();
    let px = packet.to_str().unwrap();
    let tx = translated.to_str().unwrap();
    let cx = custom.to_str().unwrap();
    let mut a = ok(&["--send-receipt", left, "side", "a"]);
    assert_eq!(a, ok(&["--send-receipt", left, "side", "c"]));
    assert!(a.get("state").is_none());
    assert_eq!(a["label"], 1);
    a["independent_note"] = json!({"permission":null});
    json_file(&packet, &a);
    assert_eq!(ok(&["--read-receipt", left, px])["answer"], "right");
    assert!(!run(&["--read-receipt", right, px]).status.success());
    // Reusing the numeric label in the other table gives the wrong answer, even in range.
    let mut wrong = a.clone();
    let rp = ok(&["--send-receipt", right, "direction", "a2"]);
    wrong["question"] = rp["question"].clone();
    wrong["codebook_sha256"] = rp["codebook_sha256"].clone();
    json_file(&translated, &wrong);
    assert_eq!(ok(&["--read-receipt", right, tx])["answer"], "behind");
    let b = ok(&["--translate-receipt", left, right, px, vocab]);
    assert_eq!(b["label"], 0);
    assert_eq!(b["translation"]["return_at_this_reading"], "unique");
    assert_eq!(b["translation"]["source_packet"], a);
    json_file(&translated, &b);
    assert_eq!(ok(&["--read-receipt", right, tx])["answer"], "ahead");
    let d = ok(&["--send-receipt", left, "side", "d"]);
    json_file(&packet, &d);
    assert_eq!(d["label"], 0);
    assert_eq!(
        ok(&["--translate-receipt", left, right, px, vocab])["label"],
        0
    );
    json_file(&packet, &a);
    let mut terms: Value = serde_json::from_slice(&std::fs::read(&vocabulary).unwrap()).unwrap();
    terms["answers_at"]["0"]
        .as_object_mut()
        .unwrap()
        .remove("left");
    json_file(&custom, &terms);
    let partial = ok(&["--translate-receipt", left, right, px, cx]);
    assert_eq!(
        partial["translation"]["return_at_this_reading"],
        "unresolved"
    );
    terms["answers_at"]["0"]["left"] = json!("ahead");
    json_file(&custom, &terms);
    let many = ok(&["--translate-receipt", left, right, px, cx]);
    assert_eq!(many["translation"]["return_at_this_reading"], "ambiguous");
    assert_eq!(
        many["translation"]["known_source_answers"],
        json!(["left", "right"])
    );
    a["label"] = json!(2);
    json_file(&packet, &a);
    assert!(!run(&["--read-receipt", left, px]).status.success());
    std::fs::remove_file(packet).unwrap();
    std::fs::remove_file(translated).unwrap();
    std::fs::remove_file(custom).unwrap();
    std::fs::remove_dir(dir).unwrap();
}

#[test]
fn exact_external_numbers_and_source_aliases_survive_lookup() {
    let digits = "91234567890123456789012345678901234567890123456789012345678901234567890";
    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let path = std::env::temp_dir().join(format!(
        "peaches-numeric-{}-{nonce}.json",
        std::process::id()
    ));
    let large = format!(
        r#"{{"chapter":"private","revision":1,"entries":[{{"key":"a.number","question":"number","given":"g","answer":"a","limit":"l","source":"work","declaration":"Sample.output","unknown":{digits},"decimal":1.00000000000000000001,"decision":null}}]}}"#
    );
    std::fs::write(&path, large).unwrap();
    let args = [
        "--index",
        path.to_str().unwrap(),
        "--record",
        "Sample.output",
    ];
    let out = ok(&args);
    assert_eq!(
        out["entry"]["unknown"].as_number().unwrap().to_string(),
        digits
    );
    assert_eq!(
        out["entry"]["decimal"].as_number().unwrap().to_string(),
        "1.00000000000000000001"
    );
    assert!(out["entry"]["decision"].is_null());
    assert!(out.get("checkpoint").is_none());
    std::fs::remove_file(path).unwrap();
}

#[test]
fn conflicting_keys_resolve_only_inside_the_selected_subject() {
    use sha2::{Digest, Sha256};
    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let dir = std::env::temp_dir().join(format!("peaches-subject-{}-{nonce}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    let entry = json!({"key":"row.return","question":"Whose row?","answer":"A separate reading.","given":"A new table.",
        "limit":"This table.","source":"Elsewhere","declaration":"Other.row"});
    let chapter = json!({"chapter":"Other","revision":1,"entries":[entry]});
    let index = dir.join("other.json");
    let manifest = dir.join("subject.sha256");
    json_file(&index, &chapter);
    let text = std::fs::read(&index).unwrap();
    std::fs::write(
        &manifest,
        format!("{:x}  reader/keystones/other.json\n", Sha256::digest(&text)),
    )
    .unwrap();
    let ix = index.to_str().unwrap();
    let mf = manifest.to_str().unwrap();
    assert!(!run(&["--index", ix, "--record", "row.return"])
        .status
        .success());
    assert_eq!(
        ok(&["--index", ix, "--record-with", mf, "row.return"])["entry"]["declaration"],
        "Other.row"
    );
    assert_eq!(
        ok(&["--index", ix, "--record-at", "ordinary-rh", "row.return"])["entry"]["declaration"],
        "CleanPeaches.all_multipliers_iff"
    );
    let altered = String::from_utf8(text).unwrap().replace(
        "\"source\":",
        "\"extra\":{\"unknown\":1,\"unknown\":2},\"source\":",
    );
    std::fs::write(&index, altered).unwrap();
    let rejected = run(&["--index", ix, "--record", "row.return"]);
    assert!(!rejected.status.success());
    assert!(String::from_utf8_lossy(&rejected.stderr).contains("Repeated JSON field"));
    std::fs::remove_file(index).unwrap();
    std::fs::remove_file(manifest).unwrap();
    std::fs::remove_dir(dir).unwrap();
}

#[test]
fn consultation_keeps_unrequested_and_unknown_inputs_distinct() {
    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let path = std::env::temp_dir().join(format!(
        "peaches-request-{}-{nonce}.json",
        std::process::id()
    ));
    let px = path.to_str().unwrap();
    let mut request = json!({"profile":"clean-peaches.consult/1","question":"row.bundles","permissions":{"share":null}});
    json_file(&path, &request);
    let plain = ok(&["--consult", px]);
    assert_eq!(plain["work_status"], "not_requested");
    assert_eq!(plain["request"], request);
    request["inputs"] = Value::Null;
    json_file(&path, &request);
    let unknown = ok(&["--consult", px]);
    assert_eq!(unknown["work_status"], "unspecified");
    assert!(unknown.get("work").is_none());
    request["inputs"] = json!([]);
    json_file(&path, &request);
    let empty = ok(&["--consult", px]);
    assert_eq!(empty["work_status"], "evaluated");
    assert_eq!(empty["work"]["reading"], "0");
    request["inputs"] = json!(["2", "7", "-1", "10"]);
    json_file(&path, &request);
    let result = ok(&["--consult", px]);
    assert_eq!(result["work"]["expression"], "2 × 7 − 10");
    assert!(result["reading"]
        .as_str()
        .unwrap()
        .contains("7 = 1 × 4 + 3, 10 = 2 × 4 + 2"));
    request["question"] = json!("rh.root");
    json_file(&path, &request);
    assert!(!run(&["--consult", px]).status.success());
    std::fs::remove_file(path).unwrap();
}

#[test]
fn the_decoder_and_the_two_subjects_can_be_read_separately() {
    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let dir = std::env::temp_dir().join(format!(
        "peaches-math-subject-{}-{nonce}",
        std::process::id()
    ));
    std::fs::create_dir(&dir).unwrap();
    let a = dir.join("a.json");
    let b = dir.join("b.json");
    let f = dir.join("packet.json");
    let mut board = json!({"questions":["name"],"subjects":{"name":{"author":"first","publish":null}},
        "states":[{"id":"a","reading":"", "answers":{"name":"0"}}]});
    json_file(&a, &board);
    board["subjects"]["name"] = json!({"author":"second"});
    json_file(&b, &board);
    let packet = ok(&["--send-receipt", a.to_str().unwrap(), "name", "a"]);
    json_file(&f, &packet);
    let decoded = ok(&["--read-receipt", b.to_str().unwrap(), f.to_str().unwrap()]);
    assert_eq!(decoded["answer"], "0");
    assert_eq!(decoded["packet"]["subject"]["author"], "first");
    assert_eq!(decoded["decoder_subject"]["author"], "second");
    assert!(decoded["decoder_subject"].get("publish").is_none());
    assert!(decoded.get("permission").is_none());
    std::fs::remove_file(a).unwrap();
    std::fs::remove_file(b).unwrap();
    std::fs::remove_file(f).unwrap();
    std::fs::remove_dir(dir).unwrap();
}

/// At one and the same ordinary Collatz start, varying the admissible
/// companions changes the first possible meeting time from 0 to 3 or 42.
#[test]
fn matching_codebooks_do_not_certify_a_relation() {
    let board = "../examples/receipts/three-clocks.json";
    let bytes = std::fs::read(board).unwrap();
    let mut data: Value = serde_json::from_slice(&bytes).unwrap();
    data["states"].as_array_mut().unwrap().pop();
    let nonce = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let dir = std::env::temp_dir().join(format!("peaches-clocks-{}-{nonce}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    let small = dir.join("two.json");
    let file = dir.join("packet.json");
    let terms = dir.join("terms.json");
    json_file(&small, &data);
    let two = small.to_str().unwrap();
    let packet = file.to_str().unwrap();
    let vocabulary = terms.to_str().unwrap();
    let measure = |b, q| ok(&["--receipt", b, q]);
    let send = |b, q, s| ok(&["--send-receipt", b, q, s]);
    for (q, bits) in [("by-0", 1), ("by-3", 1), ("by-42", 0), ("first", 2)] {
        let row = measure(board, q);
        assert_eq!(row["fixed_width_bits"], bits);
        if q != "first" {
            assert_eq!(measure(two, q)["codebook_sha256"], row["codebook_sha256"]);
        }
    }
    let mut map = json!({
        "profile":"clean-peaches.vocabulary/1",
        "source_codebook":measure(two, "by-0")["codebook_sha256"],
        "destination_codebook":measure(two, "by-3")["codebook_sha256"],
        "destination_question":"by-3",
        "answers_at":{"236201":{"no":"no","yes":"yes"}}
    });
    json_file(&terms, &map);
    let no = send(board, "by-0", "unit");
    assert_eq!(no, send(two, "by-0", "checkpoint"));
    json_file(&file, &no);
    let checked = ok(&["--translate-on-board", two, packet, vocabulary]);
    assert_eq!(checked["translation"]["checked_board"]["listed_states"], 2);
    assert_eq!(checked["translation"]["destination_answer"], "no");
    let declared = ok(&["--translate-receipt", board, board, packet, vocabulary]);
    assert_eq!(declared["translation"]["destination_answer"], "no");
    assert_ne!(declared["label"], send(board, "by-3", "unit")["label"]);
    let error = run(&["--translate-on-board", board, packet, vocabulary]);
    assert!(!error.status.success() && error.stdout.is_empty());
    assert!(String::from_utf8_lossy(&error.stderr).contains("row 3"));

    map["source_codebook"] = measure(board, "first")["codebook_sha256"].clone();
    map["answers_at"] = json!({"236201":{"0":"yes","3":"yes","42":"no"}});
    json_file(&terms, &map);
    for state in ["positive", "unit", "checkpoint"] {
        let mut p = send(board, "first", state);
        p["earlier_terms"] = json!({"permission":null,"stamp_refs":[]});
        json_file(&file, &p);
        let out = ok(&["--translate-on-board", board, packet, vocabulary]);
        assert_eq!(out["label"], send(board, "by-3", state)["label"]);
        let t = &out["translation"];
        assert_eq!(t["source_packet"], p);
        assert_eq!(t["checked_board"]["listed_states"], 3);
        let hash = format!("sha256:{:x}", <sha2::Sha256 as sha2::Digest>::digest(&bytes));
        assert_eq!(t["checked_board"]["sha256"], hash);
        let expected = if state == "checkpoint" { "unique" } else { "ambiguous" };
        assert_eq!(t["return_at_this_reading"], expected);
    }
    for path in [small, file, terms] {
        std::fs::remove_file(path).unwrap();
    }
    std::fs::remove_dir(dir).unwrap();
}

#[test]
fn an_existing_clock_board_can_become_a_portable_replacement_question() {
    let root = std::env::current_dir().unwrap().join("../examples/receipts");
    let board = root.join("three-clocks.json");
    let b = board.to_str().unwrap();
    let args = ["--retain-on-board", b, "by-0", "yes", "by-42", "yes"];
    let mut flags = args.to_vec();
    flags.push("--chapter");
    let chapter = run(&flags);
    assert!(chapter.status.success());
    let expected = serde_json::from_slice::<Value>(&chapter.stdout).unwrap();
    *flags.last_mut().unwrap() = "--record";
    let result = ok(&flags);
    assert_eq!(result["profile"], "clean-peaches.lookup/1");
    assert_eq!(result["entry"], expected["entries"][0]);
    assert_eq!(result["entry"]["comparison"]["replacement_exists"], true);
    assert!(result.get("checkpoint").is_none());
    use sha2::{Digest, Sha256};
    assert_eq!(result["index_sha256"], format!("sha256:{:x}", Sha256::digest(&chapter.stdout)));
    assert_eq!(result["entry"]["comparison"]["board_sha256"],
               format!("sha256:{:x}", Sha256::digest(std::fs::read(&board).unwrap())));

    flags[4] = "by-3";
    let denied = ok(&flags);
    let c = &denied["entry"]["comparison"];
    assert_eq!(c["status"], "conflict");
    assert_eq!(c["first_conflict"]["earlier_positive_row"], 1);
    assert_eq!(c["first_conflict"]["target_miss_row"], 2);
    assert_ne!(result["index_sha256"], denied["index_sha256"]);
    flags[4] = "absent";
    let failed = run(&flags);
    assert!(!failed.status.success() && failed.stdout.is_empty());
}

#[test]
fn a_ledger_cannot_corroborate_its_own_source() {
    let root = "../examples/two-readings";
    let path = |file: &str| format!("{root}/{file}.json");
    let board = path("board");
    let send = |b: &str, q, id| ok(&["--send-receipt", b, q, id]);
    let measure = |b: &str, q| ok(&["--receipt", b, q]);
    let nonce = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let tmp = std::env::temp_dir().join(format!("readings-{}-{nonce}", std::process::id()));
    std::fs::create_dir(&tmp).unwrap();
    let local = |name| tmp.join(name).to_str().unwrap().to_owned();
    let prefix = local("prefix.json");
    let packet = local("packet.json");
    let vocab = local("vocabulary.json");
    let mut table: Value = serde_json::from_slice(&std::fs::read(&board).unwrap()).unwrap();
    table["states"].as_array_mut().unwrap().truncate(2);
    json_file(Path::new(&prefix), &table);

    let yes = send(&prefix, "match", "fresh");
    json_file(Path::new(&packet), &yes);
    json_file(Path::new(&vocab), &json!({
        "profile": "clean-peaches.vocabulary/1",
        "source_codebook": measure(&prefix, "match")["codebook_sha256"],
        "destination_codebook": measure(&prefix, "second")["codebook_sha256"],
        "destination_question": "second",
        "answers_at": {"Is 17 prime?": {"yes":"yes", "no":"no"}}
    }));
    let translate = |b: &str| ok(&["--translate-on-board", b, &packet, &vocab]);
    assert_eq!(translate(&prefix)["translation"]["destination_answer"], "yes");

    let full: Value = serde_json::from_slice(&std::fs::read(&board).unwrap()).unwrap();
    table["states"].as_array_mut().unwrap().push(full["states"][2].clone());
    json_file(Path::new(&prefix), &table);
    // The first two codebooks still fit on three rows. The prediction breaks on row 3.
    assert_eq!(send(&prefix, "match", "copy"), yes);
    let bad = run(&["--translate-on-board", &prefix, &packet, &vocab]);
    assert!(!bad.status.success() && bad.stdout.is_empty());
    assert!(String::from_utf8_lossy(&bad.stderr).contains("row 3"));

    assert_eq!(measure(&board, "second")["labels_needed"], 3);
    for (id, answer) in [("fresh", "yes"), ("copy", "no"), ("missing", "open"), ("dissent", "no")] {
        if id != "dissent" {
            assert_eq!(send(&board, "match", id), yes);
        }
        let tagged = send(&board, "route", id);
        if id == "copy" {
            let fixture: Value = serde_json::from_slice(&std::fs::read(path("copy")).unwrap()).unwrap();
            assert_eq!(tagged, fixture);
        }
        json_file(Path::new(&packet), &tagged);
        let out = ok(&["--translate-on-board", &board, &packet, &path("route-to-second")]);
        assert_eq!(out["translation"]["destination_answer"], answer);
        assert_eq!(out["label"], send(&board, "second", id)["label"]);
        assert_eq!(out["translation"]["checked_board"]["listed_states"], 4);
        if answer == "no" {
            assert_eq!(out["translation"]["return_at_this_reading"], "ambiguous");
        }
    }
    std::fs::remove_dir_all(tmp).unwrap();
}
