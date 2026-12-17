"""Cross-check the public teaching example from three trusted local checkouts."""
import argparse
import hashlib
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
EXAMPLE = ROOT / "examples" / "two-readings"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def replay(clean, book, run_lean=False):
    # Both repositories are code dependencies, not untrusted data directories.
    sys.path.insert(0, str(book))
    from peaches_book.floor import strict_json_loads
    from compare_stamps import compare, signed_terms

    vectors = book / "vectors" / "seventeen"
    subject = (vectors / "reports.json").read_bytes()
    digest = hashlib.sha256(subject).hexdigest()
    left, right = [(vectors / name).read_bytes() for name in ("left.floor.json", "right.floor.json")]
    comparison = compare(digest, left, right)
    require(comparison["same_subject_here"], "A stamp names a different subject.")
    require(comparison["distinct_issuer_keys"], "The same issuer was counted twice.")
    a, b = signed_terms(left), signed_terms(right)
    require(a["declaration_hash"] == b["declaration_hash"], "The declarations differ.")
    require(a["terms"]["permissions"] == {}, "Unexpected permissions in the exercise.")
    judgments = a["terms"]["decisions"]

    # Floor commits to bytes. CLEAN may have a CRLF checkout of the same cases.
    demo = clean / "pilots" / "disclosure"
    cases = demo / "reports.json"
    require(strict_json_loads(cases.read_bytes()) == strict_json_loads(subject),
            "CLEAN input differs from the Book's example.")
    page = (demo / "seventeen.html").read_text(encoding="utf-8")
    marker = '<script type="application/json" id="sheet">'
    require(page.count(marker) == 1, "Expected one embedded answer sheet.")
    embedded = strict_json_loads(page.split(marker, 1)[1].split("</script>", 1)[0])
    require(embedded == {"reports": subject.decode("utf-8"),
                         "stamps": [strict_json_loads(left), strict_json_loads(right)]},
            "The offline page does not carry the Book's exact subject and stamps.")
    raw_board = subprocess.check_output(
        [sys.executable, "-B", "corroboration.py", str(cases), "--board"], cwd=clean)
    board = strict_json_loads((EXAMPLE / "board.json").read_bytes())
    require(strict_json_loads(raw_board) == board, "CLEAN disagrees with the Lean board.")
    if run_lean:
        result = subprocess.check_output(
            ["lean", "-DwarningAsError=true", "--run", "TwoReadings.lean"], cwd=EXAMPLE)
        require(strict_json_loads(result) == board, "Live Lean output differs from the stored board.")

    rows = {s["id"]: s["answers"]["second"] for s in board["states"]}
    require(len(rows) == len(board["states"]) == 4 and rows.keys() == judgments.keys(),
            "Expected one signed decision for each of the four histories.")
    require({k for k in rows if rows[k] != judgments[k]} == {"copy"}
            and judgments["copy"] == "yes" and rows["copy"] == "no",
            "Expected exactly the deliberate error on the ledger row.")
    return [(k, judgments[k], rows[k]) for k in rows]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--clean", type=Path, default=ROOT.parent / "clean-peaches")
    p.add_argument("--book", type=Path, default=ROOT.parent / "book-of-peaches")
    p.add_argument("--lean", action="store_true", help="also run Lean on TwoReadings.lean")
    args = p.parse_args()
    try:
        rows = replay(args.clean.resolve(), args.book.resolve(), args.lean)
    except (ImportError, OSError, ValueError, subprocess.CalledProcessError) as exc:
        p.exit(1, f"Could not verify the example. {exc}\n")
    print("Two valid signatures under distinct test keys bind the same four judgments.")
    print("Compared CLEAN with", "the stored board and live Lean." if args.lean else
          "the stored Lean board. Add --lean to rerun Lean.")
    print("history   signed  replay")
    for name, signed, checked in rows:
        print(f"{name:9} {signed:7} {checked:6}", "<- same mistake" if signed != checked else "")
    print("The ledger leads back to A. The unknown source stays open.")


if __name__ == "__main__":
    main()
