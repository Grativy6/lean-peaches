"""Join the public comparisons to the numbered guide. Standard library, offline."""
from base64 import b64decode, b64encode
from collections import Counter
from hashlib import sha256
from pathlib import Path
from urllib.parse import quote
import gzip
import json
import os
import re

ROOT = Path(__file__).resolve().parents[1]
LAB = ROOT / "examples/crab-apples"


def need(condition, detail):
    if not condition:
        raise ValueError(detail)


def relative(name):
    p = (ROOT / name).resolve()
    need(ROOT in p.parents and p.is_file(), name)
    return Path(os.path.relpath(p, LAB)).as_posix()


def read(p):
    return json.loads(p.read_bytes())


def script(name, value):
    return "window." + name + "=" + json.dumps(
        value, ensure_ascii=False, separators=(",", ":")).replace("<", r"\u003c") + ";\n"


def verify_samples(text, expected):
    """Compression bytes can vary by platform. The expanded TSV must be exact."""
    prefix = "window.CASES="
    need(text.startswith(prefix) and text.endswith(";\n"), "case container")
    payload = json.loads(text[len(prefix):-2])
    need(script("CASES", payload) == text and list(payload) == list(expected), "case keys or wrapping")
    for code, raw in expected.items():
        packed = b64decode(payload[code], validate=True)
        need(gzip.decompress(packed) == raw, ("saved rows", code))


def samples(expected):
    f = LAB / "samples.js"
    if f.is_file():
        saved = f.read_text(encoding="utf-8")
        try:
            verify_samples(saved, expected)
        except (ValueError, OSError, EOFError, TypeError):
            pass
        else:
            return saved
    packed = {code:b64encode(gzip.compress(raw, compresslevel=6, mtime=0)).decode("ascii")
              for code,raw in expected.items()}
    answer = script("CASES", packed)
    verify_samples(answer, expected)
    return answer


def law_links(entry, library):
    """Keep helper definitions distinct from theorems in the proof index."""
    need(entry["terms"] == library["terms"], entry["kit"])
    src = ROOT / entry["terms"]
    terms = src.read_text(encoding="utf-8")
    by_key = {row["key"]:row for row in library["rows"]}
    targets = []
    for key in entry["laws"]:
        need(re.search(r"^@@ " + re.escape(key) + r"(?: :|$)", terms, re.M), key)
        if key in by_key:
            v = by_key[key]
            targets.append(dict(name=v["name"], role="theorem", lean=relative(v["lean"]),
                                rocq=relative(v["rocq"]), line=[v["left"], v["right"]]))
        else:
            need(not key.endswith("Law"), ("missing law", key))
            pos = []
            files = []
            for lang, ext, head in [("lean", ".lean", "def "), ("rocq", ".v", "Definition ")]:
                f = src.parents[1] / lang / (src.stem + ext)
                hits = [j for j, line in enumerate(f.read_text(encoding="utf8").splitlines(), 1)
                        if line.startswith(head + key + " ")]
                need(len(hits) == 1, (f, key))
                pos.extend(hits)
                files.append(relative(f.relative_to(ROOT)))
            targets.append(dict(name=src.stem+"."+key, role="definition", lean=files[0],
                                rocq=files[1], line=pos))
    need(targets, "empty selection")
    return targets


def pages(book, bundle):
    registry = read(LAB / "registry.json")["studies"]
    rows, experiments, tables = [], {}, {}
    for c in book["cards"]:
        number = c["id"]
        code = f"{number:03}"
        fields = ("id","title","family","types","question","claim","limit","depth","first","difficulty","why","move","next")
        row = {k:c[k] for k in fields}
        row.update(room="Public", basket=c.get("basket"), tests=[])
        route = bundle["routes"][code]
        checks = route["checks"]
        need(checks, ("missing numerical experiment", code))
        need(len({e["record"] for e in checks}) == len(checks), ("duplicate use", code))
        for test in checks:
            name = test["record"]
            card = bundle["experiments"][name]
            if name not in experiments:
                experiments[name] = dict(card, cardPath=relative(test["card"]),
                    log=relative(test["log"]), py=relative(test["python"]), rs=relative(test["rust"]),
                    otherRust=[relative(x) for x in test["otherRust"]], origins=[])
            entry = experiments[name]
            if "study" in test:
                need(number == test["study"] == card["study"], (code, name))
                meta = registry[code]
                room, stem = meta["room"], meta["stem"]
                need(len(checks)==1 and meta["kit"] in {k["kit"] for k in route["kits"]}, code)
                path = "examples/crab-apples/" + room + "/"
                expected = {"record":path+f"cards/{code}/CRAB-APPLES.json",
                            "card":path+f"cards/{code}/CRAB-APPLES.html",
                            "log":path+f"returns/{code}.json", "output":path+f"results/{code}.tsv",
                            "python":path+stem+".py","rust":path+stem+".rs"}
                need(all(test[k] == value for k, value in expected.items()), (code,"crossed route"))
                record = read(ROOT / test["log"])
                need(record["study"] == number and record["title"] == c["title"] and
                     record["original"] == c["question"] and record["comparison"] == card["question"] and
                     record["scope"] == card["scope"] and record["kit"] == meta["kit"], code)
                raw = (ROOT / test["output"]).read_bytes()
                need(card["digest"] == record["digest"] == meta["digest"] == sha256(raw).hexdigest(),code)
                need(record["rows"] == meta["rows"] == raw.count(b"\n") > 0, code)
                need(raw.endswith(b"\n") and b"\r" not in raw and
                     all(line.count(b"\t") == 1 for line in raw.splitlines()), code)
                entry.update(log=relative(test["output"]), credential=relative(test["log"]),
                    inputFile=relative(path+stem+".json"), anchor=relative(meta["terms"]), rows=record["rows"],
                    command=record["command"], terms=law_links(meta,bundle["kits"][meta["kit"]]))
                tables[code] = raw
                row["room"] = room
            entry["origins"].append(code)
            row["tests"].append(name)
        row["tests"].sort(key=lambda k: experiments[k]["status"] != "Differ")
        rows.append(row)
    need(set(tables)==set(registry) and len(tables)==128 and len(set(tables.values()))==128,
         "coverage or repeated table")
    need(len(experiments)==309 and sum(len(r["tests"]) for r in rows)==348, "distinct experiments or uses")
    need(Counter(t["status"]for t in experiments.values())=={"Match":307,"Differ":2},"recorded outcomes")
    need(sum(raw.count(b"\n") for raw in tables.values())==243970, "case count")
    need(len(rows)==278 and {r["id"]for r in rows}==set(range(1,279)), "edition")
    body = dict(items=rows, experiments=experiments, summary={"count":len(tables)})
    notes = ["# Try a numerical question",
             "[Getting started](README.md) · [Interactive guide](index.html) · [Proofs and experiments](../../peachedex/guide/BASKETS.md)",
             "Open a study to see its assumptions and limits. A single calculation may serve more than one entry. The original disagreements are preserved."]
    for n,title in enumerate(book["depths"], 1):
        group = [r for r in rows if r["depth"]==n]
        notes.append(f"## {'★'*n} {title} · {len(group)}")
        for r in group:
            i=r["id"]
            notes.append(f"### [#{i:03} · {r['title']}](../../peachedex/guide/{i:03}.md)")
            notes.append(r["question"])
            items = []
            for k in r["tests"]:
                e = experiments[k]
                label = e["question"].replace("[",r"\[").replace("]",r"\]")
                items.append(f"- [{e['status']} · {label}]({quote(e['cardPath'])}) · "
                             f"[Rows or log]({quote(e['log'])}) · [Python]({quote(e['py'])}) · [Rust]({quote(e['rs'])})")
            notes.append("\n".join(items))
    return {"INDEX.md":"\n\n".join(notes)+"\n", "numbers.js":script("ORCHARD",body),
            "samples.js":samples(tables)}
