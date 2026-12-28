"""Check all forward routes. Build and export the original B01–44 decision series."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import zipfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SERIES = [
    ("Seven and one", "Did someone run the test twice?", "seven-and-one.html"),
    ("The listener", "What does the conversation give away?", "listener.html"),
    ("One allowance", "Can disconnected offices share one limit?", "offices.html"),
    ("The policy table", "Can we honor both approvals?", "policies.html"),
    ("The courier", "What can someone learn from repeated deliveries?", "courier.html"),
    ("Which quote?", "Can one supplier cover the bill?", "invoice.html"),
    ("Can D go?", "Which quotes can we leave out?", "decisions.html"),
    ("At the time", "Was the explanation true at that turn?", "histories-r2.html"),
    ("The rule book", "Which decisions did the change affect?", "same-score/index.html"),
]


def require(ok, cause):
    if not ok:
        raise ValueError(cause)


def inventory(base):
    lines = (base / "SHA256SUMS.txt").read_text(encoding="utf8").splitlines()
    pins = {}
    for line in lines:
        h, key = line.split("  ", 1)
        file = (base / key).resolve()
        require(file.is_relative_to(base.resolve()) and key not in pins, key)
        require(hashlib.sha256(file.read_bytes()).hexdigest() == h, file)
        pins[key] = h
    require("README.md" in pins and "verify.py" in pins and "index.html" in pins, base)
    return pins


def location(text, pattern):
    hits = [i for i, line in enumerate(text.splitlines(), 1) if re.match(pattern, line)]
    require(len(hits) == 1, (pattern, hits))
    return hits[0]


def inspect_card(c):
    base = (ROOT / "peachedex" / c["experiment"]["path"]).resolve().parent
    require(base.is_relative_to(ROOT / "examples"), base)
    pins = inventory(base)
    module = Path(c["proof"]["path"]).stem
    paths = [f"lean/{module}.lean", f"rocq/{module}.v", f"common/{module}.terms"]
    le, co, terms = [(base / f).read_text(encoding="utf8") for f in paths]
    laws = []
    for name in re.findall(r"^@@ (\w+Law)$", terms, re.M):
        decl = re.sub(r"([a-z])([A-Z])", r"\1_\2", name).lower()
        law = dict(name=name, declaration=decl,
                   lean=location(le, rf"^theorem {decl}\s*:\s*{name}\b"),
                   rocq=location(co, rf"^Theorem {decl}\s*:\s*{name}\b"),
                   common=location(terms, rf"^@@ {name}$"))
        laws.append(law)
    require(laws and all(x in pins for x in paths), module)
    report = (base / "results/Verification.txt").read_text(encoding="utf8")
    require("PASS rocqchk" in report and "PASS leanchecker and lean4lean" in report, base)
    return dict(id=c["id"], number=c.get("basket"), topic=c.get("series"),
                title=c["title"], question=c["question"], action=c["move"],
                result=c["claim"], scope=c["limit"], next=c["next"],
                folder=base.relative_to(ROOT / "examples").as_posix(),
                module=module, laws=laws, paths=paths, revision=c["revision"],
                rust=sorted(k for k in pins if k.startswith("rust/") and k.endswith(".rs")),
                receipt="certify.py" in pins)


def build():
    catalog = json.loads((ROOT / "peachedex/catalog.json").read_bytes())
    # Version 1 exports exactly B01–44 and includes the two pie-fair references.
    # Later series have multiple modules per basket or share an experiment.
    # Check the complete crosswalk separately before building the stable v1 files.
    all_cards = [c for c in catalog["cards"] if c.get("fruit") == "basket"]
    ids = sorted((c["basket"], c["id"]) for c in all_cards if c.get("basket"))
    require(ids == [(i, i + 169) for i in range(1, 110)], "forward sequence changed")
    require(sorted(c["id"] for c in all_cards if not c.get("basket"))==[168,169], "pie fair")
    for c in all_cards:
        for ref in (c["experiment"], c["proof"], c["guide"], c["record"], *c["companions"]):
            file = (ROOT / "peachedex" / ref["path"]).resolve()
            require(file.is_relative_to(ROOT) and hashlib.sha256(file.read_bytes()).hexdigest()==ref["sha256"], file)
    rows = [inspect_card(c) for c in all_cards if c["id"] <= 213]
    baskets = sorted([x for x in rows if x["number"]], key=lambda x: x["number"])
    others = [x for x in rows if not x["number"]]
    require([r["number"] for r in baskets] == list(range(1, len(baskets)+1)), "missing basket")
    require(all(r["topic"] in range(1, len(SERIES)+1) for r in baskets), "unknown series")
    all_laws = [r["module"]+"."+a["name"] for r in rows for a in r["laws"]]
    require(len(set(all_laws)) == len(all_laws), "duplicate qualified law")
    count = sum(len(x["laws"]) for x in baskets)
    payload = dict(format="decision-baskets/1", guides=SERIES, count=count, baskets=baskets, fair=others)
    root = json.dumps(payload, ensure_ascii=False, indent=2)+"\n"
    js = "// Generated by build.py for offline use.\nwindow.BASKETS = " + json.dumps(
         payload, ensure_ascii=False, separators=(",", ":")) + ";\n"
    guide = ["# Decision baskets", "", '**[All 109 forward baskets](../../peachedex/guide/BASKETS.md)** · [B45 and later](../../peachedex/guide/214.md) · [Sunflower geometry](../../peachedex/guide/238.md) · [Sunflowers and shells](gold-window/README.md) · [Evidence](../pairs/MAP.md)', "", 'The reader and inventory below preserve the first 44 decision studies. The complete guide also covers the later comparisons.', "", "[Lean PEACHES](../../README.md) · [Peachédex](../../peachedex/README.md) · [Offline browser](index.html) · [Proof and replay map](MAP.md) · [Machine index](guide.json)", "",
        f"**{len(baskets)} studies · {count} shared law statements · {len(SERIES)} routes.** Each basket includes an experiment, a readable argument, the common statement, proofs in Lean and Rocq, and a way to try to break the claim.", "",
        "## Start with one decision", "",
        "- [Did two reports describe two tests?](run-names/README.md) Try assigning two different names to one test. Inspect exactly which information resolves the ambiguity.",
        "- [Can both approvals hold?](missing-row/README.md) Read the two promises separately. Let each one tell you what a row nobody filled in would have to say.",
        "- [Did the new review keep the old approvals?](same-score/README.md) Both reports say 348. Follow the 48 decisions that changed. [One-page example](same-score/example.pdf)",
        "- [How many distinct rules are on this list?](one-line-twice/README.md) Switch between choices 27 and 29. [One-page example](one-line-twice/example.pdf)", "",
        "For the interactive edition, [download the repository](https://github.com/Grativy6/lean-peaches/archive/refs/heads/main.zip), extract it and open **examples/baskets/index.html**. No account, model or web server is needed. The Markdown studies below open directly on GitHub.", "",
        "## What the numbers count", "",
        "B numbers are stable within this collection. The numbered Peachédex has a separate sequence. The count includes each named law once per defining module. Two proofs of one statement count once. Copied dependencies, helper lemmas and generated examples add no new entries. A shared statement can still describe the wrong problem. Inspect its assumptions before adopting it.", ""]
    for i, (title, question, href) in enumerate(SERIES, 1):
        these = [r for r in baskets if r["topic"] == i]
        guide.extend([f"## {i:02} · {title}", "", f"**{question}** [Open offline]({href})", "",
                      "| Basket | Read the study | Shared laws | Open offline |", "| --- | --- | ---: | --- |"])
        for r in these:
            folder = r["folder"].removeprefix("baskets/")
            guide.append(f"| [B{r['number']:02}](../../peachedex/guide/{r['id']:03}.md) | [{r['title']}]({folder}/README.md) | [{len(r['laws'])}]({folder}/MAP.md) | [Try it]({folder}/index.html) |")
        guide.append("")
    guide.extend(["## A second route into the same idea", "",
        "At the pie fair, one photograph can leave every sale open. [Combine two photographs](../bell-at-the-fair/two-covers/README.md), then [compare all three](../bell-at-the-fair/three-covers/README.md). These two PEARs have their own numbers and are outside the decision-basket total.", "",
        "Christopher D. Pang with Hearthline · [How to make a PEAR](../bell-at-the-fair/two-covers/PEAR.md) · [Run the checks](MAP.md)"])
    return payload, {"guide.json": root, "guide.js": js, "README.md": "\n".join(guide)+"\n"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Regenerate guide data and Markdown")
    parser.add_argument("--kit", type=int, help="Export one basket by B number")
    parser.add_argument("--out", type=Path, help="New ZIP path for --kit")
    a = parser.parse_args()
    payload, generated = build()
    for k, data in generated.items():
        p = HERE / k
        if a.write:
            p.write_bytes(data.encode())
        require(p.read_bytes() == data.encode(), f"Regenerate {k}")
    if a.kit is not None or a.out is not None:
        require(a.kit in range(1, len(payload["baskets"])+1) and a.out, "This exporter covers B01–B44. Use --kit N --out NEW.zip.")
        base = ROOT / "examples" / payload["baskets"][a.kit-1]["folder"]
        with zipfile.ZipFile(a.out, "x") as z:
            for key in sorted([*inventory(base), "SHA256SUMS.txt"]):
                z.writestr(zipfile.ZipInfo(key, date_time=(2026, 12, 26, 0, 0, 0)),
                           (base / key).read_bytes(), compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    print("PASS", len(payload["baskets"]), "baskets,", payload["count"], "laws,",
          len(payload["fair"]), "fair studies,", sum(len(x["laws"]) for x in payload["fair"]), "fair laws")


if __name__ == "__main__":
    main()
