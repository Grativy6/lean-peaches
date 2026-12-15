"""Exercise the standalone Lean producer and the existing Rust decoder."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile


SOURCE = Path(__file__).with_name("Seventeen.lean").resolve()


def produce(*args):
    return subprocess.check_output(["lean", "--run", SOURCE, *args], cwd=SOURCE.parents[2])


def check(reader, folder):
    def use(*args):
        return json.loads(subprocess.check_output([reader, *args]))

    board = folder / "reports.json"
    board.write_bytes(produce("--board"))
    rows = json.loads(board.read_bytes())["states"]
    assert len(rows) == 207
    assert len({r["id"] for r in rows}) == 207
    for row in rows:
        n, p, d = [int(part[1:]) for part in row["id"].split(".")]
        assert n in (317, 318, 319) and p >= 0 and d >= 0 and p + 2*d == 137
        assert row["reading"] == f"{n}/137"
        assert row["answers"]["pair"] == f"{p}/{d}"
        for field, cap in (("rule", n), ("changedCap", 318)):
            passes = 21747000 * (cap+1) * 137 <= (995499 - 150*137 - d)**2
            assert row["answers"][field] == ("inside" if passes else "open")

    rule = use("--receipt", board, "rule")
    pair = use("--receipt", board, "pair")
    next_cap = use("--receipt", board, "changedCap")
    assert (rule["fixed_width_bits"], pair["fixed_width_bits"]) == (1, 7)
    assert [len(r["answers_in_label_order"]) for r in rule["decoder"]] == [1, 2, 1]
    packet = folder / "packet.json"
    packets = {}
    for cap, result in [(317, "all_pass"), (318, "split"), (319, "all_open")]:
        for p, d in [(19, 59), (17, 60)]:
            out = use("--send-receipt", board, "rule", f"n{cap}.p{p}.d{d}")
            packets[cap, d] = out
            packet.write_text(json.dumps(out), encoding="utf-8")
            answer = use("--read-receipt", board, packet)["answer"]
            assert answer == ("inside" if cap < 318 or (cap == 318 and d < 60) else "open")
        assert (packets[cap, 59] != packets[cap, 60]) == (cap == 318)
        raw = produce("--chapter", str(cap), "137")
        chapter = folder / f"case-{cap}.json"
        chapter.write_bytes(raw)
        lookup = use("--index", chapter, "--record", "split.allowance")
        assert lookup["index_sha256"] == "sha256:" + sha256(raw).hexdigest()
        assert "checkpoint" not in lookup
        entry = lookup["entry"]
        assert entry["input"] == {"cap": cap, "total": 137}
        assert entry["verdict"] == result
        assert entry["turn_cut_if_split"] == (60 if cap == 318 else None)

    # Both 317 rows sent the same answer. Blindly copying it at 318 fails.
    terms = folder / "terms.json"
    vocabulary = {
        "profile": "clean-peaches.vocabulary/1",
        "source_codebook": rule["codebook_sha256"],
        "destination_codebook": next_cap["codebook_sha256"],
        "destination_question": "changedCap",
        "answers_at": {
            "317/137": {"inside": "inside"},
            "318/137": {"inside": "inside", "open": "open"},
            "319/137": {"open": "open"},
        },
    }
    terms.write_text(json.dumps(vocabulary), encoding="utf-8")
    packet.write_text(json.dumps(packets[317, 59]), encoding="utf-8")
    changed = subprocess.run([reader, "--translate-on-board", board, packet, terms],
                             capture_output=True)
    assert changed.returncode and not changed.stdout
    assert b"Vocabulary fails at board row 61." in changed.stderr
    print("207 cases. One bit for the test, seven for the pair. Changed cap caught at row 61.")


if __name__ == "__main__":
    if len(sys.argv) != 2 or not __debug__:
        raise SystemExit("Use python3 check_seventeen.py /path/to/clean-peaches-reader without -O.")
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(sys.argv[1]).resolve(strict=True), Path(tmp))
