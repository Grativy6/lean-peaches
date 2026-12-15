"""Read the eleven original finite boards, optionally verify and export with Rust."""
import argparse
from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
# Stable prefixes keep the public questions at the original handoff addresses.
BOARDS = {
    "a.1": ("a/board.json", "Six probes and a possible stop"),
    "a.2": ("a/bracket/board.json", "Three circles"),
    "a.3": ("a/roundness/board.json", "Height or radius"),
    "b.1": ("b/frame/frame.board.json", "A moving dial"),
    "b.2": ("b/later-bounds/follow137.json", "Tightening allowances"),
    "b.3": ("b/mixed.board.json", "Two hidden waves"),
    "b.4": ("b/nine/missing.board.json", "Three empty marks"),
    "b.5": ("b/one-total/compare137.json", "Two decisions at 137"),
    "b.6": ("b/pressure/turns.board.json", "Pressure and turn"),
    "b.7": ("b/ring.board.json", "Identical samples on a circle"),
    "b.8": ("b/shared-pressure/eight.json", "Two overlapping clocks"),
}


def compare(reader, path, question, states, bits):
    raw = subprocess.check_output([reader, "--receipt", path, question])
    report = json.loads(raw)
    tables = {row["reading"]: row["answers_in_label_order"] for row in report["decoder"]}
    expected = {s["id"]: (s["reading"], s["answers"][question]) for s in states}
    actual = {r["state"]: (r["reading"], tables[r["reading"]][r["label"]])
              for r in report["receipts"]}
    if (report["fixed_width_bits"] != bits or report["question"] != question
            or len(report["receipts"]) != len(states) or actual != expected):
        raise ValueError(f"Decoder mismatch in {path.name}, {question}")


def inventory(reader=None):
    entries, count = [], 0
    for prefix, (name, topic) in BOARDS.items():
        path = HERE / name
        data = path.read_bytes()
        board = json.loads(data)
        states = board["states"]
        if not states or len({s["id"] for s in states}) != len(states):
            raise ValueError(f"Empty or repeated state in {name}")
        for q in board["questions"]:
            subject = board.get("subjects", {}).get(q)
            if isinstance(subject, dict) and subject.get("source_sha256"):
                if sha256((path.parent / subject["source"]).read_bytes()).hexdigest() != subject["source_sha256"]:
                    raise ValueError(f"Source mismatch for {name}, {q}")
            groups = defaultdict(set)
            for state in states:
                groups[state["reading"]].add(state["answers"][q])
            largest = max(map(len, groups.values()))
            bits = (largest - 1).bit_length()
            if reader is not None:
                compare(reader, path, q, states, bits)
            count += len(states)
            entries.append({
                "key": f"{prefix}.{q}",
                "question": f"{topic}. How many extra bits for ‘{q}’?",
                "given": f"{len(states)} listed states, one shared reading rule and decoder. Fixed-width labels.",
                "answer": f"{bits} extra {'bit' if bits == 1 else 'bits'}. At most {largest} distinct "
                          f"{'answer fits' if largest == 1 else 'answers fit'} one reading.",
                "limit": "This prices an answer on the supplied table. The table alone cannot verify "
                         "its physical assumptions or price the measurement.",
                "source": path.relative_to(ROOT).as_posix(),
                "board_sha256": sha256(data).hexdigest(),
                "question_id": q, "subject": subject, "bits": bits,
                "evidence": "Count distinct answers per reading and take the largest count. "
                            "The export checks every supplied state against its decoded answer.",
            })
    if len(entries) != 44 or count != 1826 or len({e['key'] for e in entries}) != 44:
        raise ValueError("Unexpected board inventory")
    return entries, count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reader", type=Path, help="Path to the built clean-peaches-reader")
    parser.add_argument("--shelf", action="store_true", help="Emit the verified lookup array on stdout")
    args = parser.parse_args()
    if args.shelf and not args.reader:
        parser.error("--shelf requires --reader")
    reader = args.reader.resolve(strict=True) if args.reader else None
    entries, count = inventory(reader)
    if args.shelf:
        with TemporaryDirectory() as tmp:
            src = Path(tmp) / "ring-rooms.json"
            chapter = {"chapter": "How many bits does the next question need?",
                       "revision": 1, "entries": entries}
            src.write_bytes(json.dumps(chapter, ensure_ascii=False, separators=(",", ":")).encode())
            packet = subprocess.check_output([reader, "--index", src, "--shelf",
                                               *(e["key"] for e in entries)])
            if [r["entry"] for r in json.loads(packet)] != entries:
                raise ValueError("Unexpected lookup output")
            sys.stdout.buffer.write(packet)
    else:
        for row in entries:
            print(row["key"], row["bits"], "bits")
        print(f"{len(BOARDS)} boards, {len(entries)} questions, {count} state answers.")
        if reader:
            print("Every decoded answer and fixed-width price matched.")


if __name__ == "__main__":
    main()
