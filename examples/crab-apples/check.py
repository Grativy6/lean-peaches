"""Replay the numerical companions added after PR 71. Python 3.11+, Rust 2021."""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
REVISION = "1b20b6c61a1fc8a64895772c38127fe46f348c95"
SUITES = {
    "A": "bounds memory menus meters pascal square warning".split(),
    "B": "edges names offsets orchard paths rows windows".split(),
    "forward": "clock desks measures ring shapes tracks".split(),
}


def need(condition, reason):
    if not condition:
        raise ValueError(reason)


def read(f):
    return json.loads(f.read_bytes())


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def path(p):
    return p.relative_to(ROOT).as_posix()


def lines(q):
    return " ".join(map(str, q))


def canonical(cases, replies):
    return "".join(lines(q) + "\t" + lines(a) + "\n"
                   for q, a in zip(cases, replies, strict=True)).encode("ascii")


def first(left, right):
    for j, (a, b) in enumerate(zip(left, right)):
        if a != b:
            return j
    return min(len(left), len(right)) if len(left) != len(right) else None


def catalog():
    book = read(ROOT / "peachedex/catalog.json")
    reg = read(HERE / "registry.json")
    need(reg["revision"] == REVISION, "baseline revision")
    keys = reg["studies"]
    need(len(keys) == 128, "study count")
    lookup = {f"{c['id']:03}": c for c in book["cards"]}
    kits = read(ROOT / "examples/pairs/kits.json")
    return keys, lookup, kits


def bindings(code, entry, original, kit, spec, record, card):
    room, stem = entry["room"], entry["stem"]
    i = int(code)
    need(original["id"] == record["study"] == card["study"] == i, (code, "other study"))
    need(i in kit["ids"] and entry["kit"] == record["kit"] and room == record["room"],
         (code, "wrong kit"))
    proof = original["proof"] or {}
    need((proof.get("qualified") or proof.get("name")) == record["proof"], code)
    need(original["title"] == record["title"] and original["question"] == record["original"], code)
    need(record["comparison"] == card["question"] == spec["question"], (code, "question"))
    for field in ("scope", "python", "rust", "shared", "limits"):
        need(spec[field] == card[field] and card[field], (code, field))
    need(spec["control"] == record["control"] and spec["scope"] == record["scope"], code)
    need(entry["rows"] == record["rows"] == spec["cases"] > 0 and
         record["changedRow"] == 1 + record["rows"] // 2, (code, "count"))
    need(entry["digest"] == record["digest"] == card["digest"] and card["status"] == "Match", code)
    need(entry["terms"] == kit["terms"], code)
    terms = ROOT / kit["terms"]
    paired = [terms, terms.parents[1] / "lean" / (terms.stem + ".lean"),
              terms.parents[1] / "rocq" / (terms.stem + ".v")]
    source = [p.read_text(encoding="utf8") for p in paired]
    for key in entry["laws"]:
        need(re.search(r"^@@ " + re.escape(key) + r"(?: :|$)", source[0], re.M), (code, key))
        need(all(re.search(r"\b" + re.escape(key) + r"\b", s) for s in source[1:]), (code, key))
    if room == "B":
        link = spec["link"]
        need(link == card["link"] and link["title"] == original["title"] and
             link["proof"] == record["proof"] and link["original"] == record["original"] and
             link["laws"].split() == entry["laws"], (code, "prior selection"))
        # Original Markdown changed when it acquired the card. Its previous bytes
        # belong to PR 71. Verify those separately with --history.
        pins = {path(p): sha(p.read_bytes()) for p in paired}
        pins[f"peachedex/guide/{code}.md"] = entry["priorPage"]
        need(pins == link["pins"], (code, "original references"))
    need(record["command"] == card["receipt"] == f"python3 -B examples/crab-apples/check.py {i}",
         (code, "replay"))
    d = HERE / room
    inputs = [stem + ext for ext in (".py", ".rs", ".json")] + spec.get("inputs", [])
    need(all(Path(x).name == x and (d / x).resolve().parent == d for x in inputs), "reader input")
    need(record["sources"] == {path(d / x): sha((d / x).read_bytes()) for x in inputs},
         (code, "source identity"))


def saved(code, entry, original, kit, history):
    room, stem = entry["room"], entry["stem"]
    need(room in SUITES and stem in SUITES[room] and re.fullmatch(r"\d{3}", code), code)
    d = HERE / room
    record = read(d / "returns" / (code + ".json"))
    card_file = d / "cards" / code / "CRAB-APPLES.json"
    output = d / "results" / (code + ".tsv")
    need(record["table"] == path(output) and record["card"] == path(card_file), code)
    card = read(card_file)
    spec = read(d / (stem + ".json"))[code]
    bindings(code, entry, original, kit, spec, record, card)
    page = card_file.with_suffix(".html").read_text(encoding="utf8")
    marker = '<script id="saved" type="application/json">'
    need(page.count(marker) == 1 and json.loads(page.split(marker)[1].split("</script>")[0]) == card,
         (code, "card presentation"))
    raw = output.read_bytes()
    need(sha(raw) == entry["digest"] and raw.count(b"\n") == entry["rows"] and raw.endswith(b"\n")
         and b"\r" not in raw, (code, "case table"))
    if history:
        old = subprocess.check_output(["git", "show", f"{REVISION}:peachedex/guide/{code}.md"], cwd=ROOT)
        need(sha(old) == entry["priorPage"], (code, "prior page"))
    return spec, card, raw


def rust(exe, i, cases):
    protocol = "".join(lines(v) + "\n" for v in cases).encode("ascii")
    run = subprocess.run([exe, str(i)], input=protocol, capture_output=True, cwd=exe.parent, timeout=180)
    need(run.returncode == 0 and not run.stderr, (i, run.stderr[:240]))
    got = [list(map(int, l.split())) for l in run.stdout.splitlines()]
    need(len(got) == len(cases) and all(got) and
         "".join(lines(row) + "\n" for row in got).encode() == run.stdout, (i, "serialization"))
    return got


def replay(d, stem, jobs):
    # The fixed local module names above are the only code paths. No command
    # or executable name is taken from the text of an incoming receipt.
    py = d / (stem + ".py")
    sys.path.insert(0, str(d))
    try:
        handle = importlib.util.spec_from_file_location("experiment", py)
        ref = importlib.util.module_from_spec(handle)
        handle.loader.exec_module(ref)
    finally:
        sys.path.pop(0)
    with TemporaryDirectory(prefix="crab-apples-") as tmp:
        exes = []
        for level in ("0", "3"):
            exe = Path(tmp) / (("test" + level) + (".exe" if sys.platform == "win32" else ""))
            subprocess.run(["rustc", "--edition=2021", "-Dwarnings", "-C", "overflow-checks=yes",
                            "-C", "opt-level=" + level, str(py.with_suffix(".rs")), "-o", str(exe)],
                           check=True, timeout=180, cwd=tmp)
            exes.append(exe)
        for i, (spec, card, expected) in jobs:
            cases = ref.cases(i)
            need(spec["cases"] == len(cases) == len(set(cases)), (i, "population"))
            replies = [ref.solve(i, q) for q in cases]
            need(all(r and all(type(z) is int for z in r) for r in replies), (i, "reply type"))
            for exe in exes:
                for reverse in (False, True):
                    order = cases[::-1] if reverse else cases
                    actual = rust(exe, i, order)
                    if reverse:
                        actual.reverse()
                    bad = first(replies, actual)
                    if bad is not None:
                        raise ValueError((i, exe.name, reverse, cases[bad], replies[bad], actual[bad]))
            altered = actual.copy()
            middle = len(cases) // 2
            altered[middle] = actual[middle][:]
            altered[middle][-1] += 1
            need(first(replies, altered) == middle, "changed answer missed")
            need(ref.inspect(i, list(zip(cases, replies))) == card["finding"], (i, "control"))
            need(canonical(cases, replies) == expected, (i, "different recorded result"))
            print(f"PASS {i:03} {len(cases)} cases, changed row {middle + 1} {sha(expected)}", flush=True)


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled")
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("ids", type=int, nargs="*", help="Original study numbers. Default all 128.")
    cli.add_argument("--records", action="store_true", help="Check stored files only. No compiler needed.")
    cli.add_argument("--history", action="store_true", help="Also check PR 71 pages in a complete Git checkout.")
    args = cli.parse_args()
    keys, original, kits = catalog()
    todo = [f"{i:03}" for i in args.ids] or sorted(keys)
    need(len(set(todo)) == len(todo) and set(todo) <= set(keys), "Unknown or repeated study number")
    jobs = {}
    total = 0
    for code in todo:
        item = keys[code]
        run = saved(code, item, original[code], kits[item["kit"]], args.history)
        jobs.setdefault((item["room"], item["stem"]), []).append((int(code), run))
        total += item["rows"]
    if not args.records:
        print(sys.version.split()[0], subprocess.check_output(["rustc", "--version"], text=True).strip())
        for (room, stem), work in jobs.items():
            replay(HERE / room, stem, work)
    print("PASS", len(todo), "studies,", total, "rows,", "records only" if args.records else "fresh replays")


if __name__ == "__main__":
    main()
