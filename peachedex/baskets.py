"""Join the proof kits to the guide. No writes, compilers or network."""
from collections import Counter
from functools import lru_cache
from pathlib import Path
import json
import re
from urllib.parse import quote

ROOT = Path(__file__).resolve().parent.parent


def need(value, msg):
    if not value:
        raise ValueError(msg)


@lru_cache(None)
def read(path):
    target = (ROOT / path).resolve()
    need(ROOT in target.parents and target.is_file(), path)
    return target.read_text(encoding="utf-8")


def compact(name):
    return name.replace("/", "-")


def link(path):
    return "../../" + path


def collect(book):
    spec = book["basketEdition"]
    kits, routes = (json.loads(read(spec[k][3:])) for k in ("kits", "routes"))
    answers = {name: (int(size), int(bits)) for name, size, bits in
               (line.split("\t") for line in read(spec["answers"][3:]).splitlines())}
    rows = [line.split("\t") for line in read(spec["inventory"][3:]).splitlines()]
    names = Counter(row[1].split(".")[-1] for row in rows)
    need(len(answers) == len(rows) and len(names) > 0, "law table")
    ids = {f"{c['id']:03}": c for c in book["cards"]}
    need(routes.keys() == ids.keys(), "study coverage")
    need(len(set(map(compact, kits))) == len(kits), "duplicate kit slug")
    for item in kits.values():
        item["rows"] = []
        for log in item["logs"]:
            need(read(log), log)
    for code, name, mode, key, le, ls, ro, rs, common, cs in rows:
        item = kits[code]
        module, leaf = name.split(".")
        size = names[leaf]
        need(answers[name] == (size, (size - 1).bit_length()), name)
        need(mode in ("body", "name") and item["terms"] == common, key)
        for file, loc, ext in [(le, ls, ".lean"), (ro, rs, ".v")]:
            need(file.startswith(item["folder"] + "/") and Path(file).name == module+ext, file)
            need(int(loc)>0 and re.match(r"(?:theorem|Theorem|Lemma) "+re.escape(leaf)+r"\b",
                                         read(file).splitlines()[int(loc)-1]), (file, loc))
        need(int(cs)>0 and read(common).splitlines()[int(cs)-1].split(" : ")[0]=="@@ "+key, key)
        item["rows"].append(dict(name=name, mode=mode, key=key, lean=le, left=int(ls),
                                 rocq=ro, right=int(rs), at=int(cs), count=size, bits=answers[name][1]))
    cards = {}
    for ref, entry in routes.items():
        c = ids[ref]
        need(entry["kits"], ref)
        for pick in entry["kits"]:
            lib = kits[pick["kit"]]
            need(c["id"] in lib["ids"] and lib["rows"] and pick["scope"], ref)
            allowed = {v["name"] for v in lib["rows"]}
            pick["report"] = lib["logs"][0]
            need(set(pick["focus"]) <= allowed, (ref, pick["focus"]))
            if c.get("basket"):
                chosen = c["proof"]["qualified"]
                need(chosen in allowed, (ref, chosen))
                primary = next(v for v in lib["rows"] if v["name"]==chosen)
                need(c["proof"]["path"]=="../"+primary["lean"] and c["proof"]["line"]==primary["left"], (ref,"primary"))
                need(not pick["focus"] or pick["focus"][0]==chosen, (ref,"wrong first selection"))
                if c["record"]["path"][3:] in lib["logs"]:
                    pick["report"] = c["record"]["path"][3:]
                if not pick["focus"]:
                    pick["focus"] = [chosen]
        for test in entry["checks"]:
            for file in [test[k] for k in ("card","record","python","rust","log")] + test["otherRust"]:
                need(read(file), file)
            key = test["record"]
            result = json.loads(read(key))
            need(result["status"] in ("Match","Differ") and result["digest"] in read(test["log"]), key)
            found = re.search(r'<script id="saved" type="application/json">(.*?)</script>',read(test["card"]),re.S)
            need(found and json.loads(found[1])==result, key)
            cards[key] = result
    for kit, item in kits.items():
        actual = sorted(int(ref) for ref, data in routes.items()
                        for use in data["kits"] if use["kit"] == kit)
        need(actual == sorted(item["ids"]), kit)
    need(sum(len(v["rows"]) for v in kits.values()) == len(answers), "coverage")
    return dict(kits=kits, routes=routes, experiments=cards, revision=spec["revision"])


def kit_link(key):
    return "lemmas/" + compact(key) + ".md"


def summary(ref, bundle):
    entry = bundle["routes"][ref]
    records = bundle["experiments"]
    checks = entry["checks"]
    return {"kits":[p["kit"] for p in entry["kits"]],
            "rows":sum(len(bundle["kits"][p["kit"]]["rows"]) for p in entry["kits"]),
            "comparisons":len(checks), "differences":sum(records[x["record"]]["status"]=="Differ" for x in checks),
            "offline":"index.html#peach/"+str(int(ref))+"/basket"}


def entry_md(ref, data):
    entry = data["routes"][ref]
    parts = ["## Inside the basket",
             f"[Open the numerical guide offline](../../examples/crab-apples/index.html#{ref}) · [How to replay](../../examples/crab-apples/README.md#replay)"]
    for pick in entry["kits"]:
        key = pick["kit"]
        kit = data["kits"][key]
        slot = next((v for v in kit["rows"] if pick["focus"] and v["name"] == pick["focus"][0]), kit["rows"][0])
        parts.append(f"**{pick['tag']}** · {pick['scope']}")
        parts.append(f"[🍑 Lean]({link(slot['lean'])}) · [🍐 Rocq]({link(slot['rocq'])}) · "
                     f"[All {len(kit['rows'])} pairs in this kit]({kit_link(key)}) · "
                     f"[Run record]({link(pick['report'])})")
    parts.append("[🦀🍎 Python and Rust](../../examples/pairs/README.md) independently check these declaration addresses. "
                 "Where the same short name occurs elsewhere, the kit table shows how many possibilities remain.")
    for test in entry["checks"]:
        item = data["experiments"][test["record"]]
        label = "Related experiment" if test.get("related") else "Numerical comparison"
        parts.append(f"**{label} · {item['status']}** · {item['question']}\n\n"
                     f"{item['finding']} {item['limits']}\n\n"
                     f"[Card]({link(test['card'])}) · [Python]({link(test['python'])}) · "
                     f"[Rust]({link(test['rust'])}) · [Record]({link(test['log'])})")
        if test.get("output"):
            parts.append(f"[Exact case table]({link(test['output'])}) · Run from the repository root with `{item['receipt']}`.")
    return "\n\n".join(parts)


def pages(book, bundle):
    result = {}
    catalog = {c["id"]:c for c in book["cards"]}
    for code, kit in bundle["kits"].items():
        def pin(file, n):
            revision = kit.get("revision", bundle["revision"])
            return "https://github.com/Grativy6/lean-peaches/blob/"+revision+"/"+quote(file, safe="/")+"#L"+str(n)
        text = ["# "+code+" · "+kit["scope"],
                "[All baskets](../BASKETS.md) · [How to read this table](../../../examples/pairs/README.md) · "
                "[Local statements](../../../"+kit["terms"]+")",
                " · ".join(f"[#{i:03} {catalog[i]['title']}](../{i:03}.md)" for i in kit["ids"]),
                "The last two columns count possible declarations and the extra fixed-width bits needed if the reader "
                "gets only the short name. These are properties of this edition’s table. A short name can occur in several kits. "
                "Read both definitions before inferring that the proofs agree in meaning.",
                " · ".join(f"[Record {j}](../../../{f})" for j,f in enumerate(kit["logs"],1)),
                "| Name | Lean | Rocq | Statement | Short name matches | Bits |\n| --- | --- | --- | --- | ---: | ---: |"]
        for r in kit["rows"]:
            text[-1] += (f"\n| {r['name']} | [L{r['left']}]({pin(r['lean'],r['left'])}) | "
                         f"[L{r['right']}]({pin(r['rocq'],r['right'])}) | "
                         f"[{r['key']}]({pin(kit['terms'],r['at'])}) | {r['count']} | {r['bits']} |")
        result["guide/"+kit_link(code)] = "\n\n".join(text)+"\n"
    listing = ["# Find a basket", "[All numerical experiments](../../examples/crab-apples/INDEX.md) · [Thirty Chords](../../examples/crab-apples/forward/chords/README.md)", "[Start by depth](DEPTH.md) · [Reading walks](WALKS.md) · "
               "[Two readers, one name](../../examples/pairs/README.md) · [Check the edition](../MAP.md)",
               "Choose a question for its limits and results, or a kit for the named lines in both languages. "
               "Every kit has a Python and Rust address check. The last column counts additional numerical experiments. "
               "Some kits and experiments serve several questions. A difference is a recorded disagreement to inspect.",
               "Try [the build that reused a previous program](249.md#inside-the-basket) or [the swapped labels](263.md#inside-the-basket)."]
    for n, title in enumerate(book["depths"],1):
        listing.extend(["## "+"★"*n+" "+title,
                        "| Question | Proof kits | Numerical comparisons |\n| --- | --- | --- |"])
        for c in catalog.values():
            if c["depth"] != n:
                continue
            ident=f"{c['id']:03}"
            k=summary(ident,bundle)
            tabs=" · ".join(f"[{x}]({kit_link(x)})" for x in k["kits"])
            count=str(k["comparisons"]) if k["comparisons"] else "—"
            if k["differences"]:
                count+=" · **Differ**"
            listing[-1]+=f"\n| [#{ident} · {c['title']}]({ident}.md#inside-the-basket) | {tabs} | {count} |"
    result["guide/BASKETS.md"]="\n\n".join(listing)+"\n"
    return result
