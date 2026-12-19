"""Refresh or verify the embedded Lean declarations and their axiom reports."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
AXES = ("propext", "Classical.choice", "Quot.sound")
NAMES = ("bare", "Q", "C", "CQ", "P", "PQ", "PC", "PCQ")
START = '<script type="application/json" id="evidence">'
END = "</script>"


def dependencies(line):
    if line.endswith(" does not depend on any axioms"):
        return set()
    found = re.fullmatch(r"'.+' depends on axioms: \[(.*)\]", line)
    assert found, line
    return set(found[1].split(", "))


def declarations(source):
    return dict(re.findall(r"^theorem (\w+) (.+?(?:\n  .+)*)$", source, re.M))


def lookup(output, name):
    row, = [s for s in output.splitlines() if s.startswith("'" + name + "' ")]
    return row


def build_pairs(root):
    lines = ["import Cube", "namespace Pair"]
    pairs = []
    for i, a in enumerate(NAMES):
        for j, b in enumerate(NAMES):
            name = f"compare_{i:03b}_{j:03b}"
            proof = f"theorem {name} : Cube.{a} = Cube.{b} := rfl"
            lines.extend([proof, "#print axioms " + name])
            pairs.append(dict(name=name, proof=proof))
    lines.append("end Pair")
    (root / "Pairs.lean").write_text("\n".join(lines) + "\n", encoding="utf8")
    return pairs


def replay(root):
    env = dict(os.environ, LEAN_PATH=str(root))

    def lean(*args):
        result = subprocess.run(["lean", *args], cwd=root, env=env, text=True,
                                encoding="utf8", stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode:
            raise SystemExit(result.stdout)
        return result.stdout.strip()

    version = lean("--version")
    print(version)
    pin = (HERE.parents[1] / "lean-toolchain")
    if pin.exists():
        assert "version " + pin.read_text().strip().split(":v")[-1] + "," in version, version

    def module(name):
        src = HERE / (name + ".lean")
        shutil.copyfile(src, root / src.name)
        output = lean("-j2", "-DwarningAsError=true", "-o", name + ".olean", src.name)
        return declarations(src.read_text(encoding="utf8")), output

    cube, log = module("Cube")
    assert set(cube) == set(NAMES)
    corners = []
    sets = []
    for i, name in enumerate(NAMES):
        assert cube[name].startswith(": (17 : Nat) / 0 = 0 :=")
        r = lookup(log, "Cube." + name)
        axes = dependencies(r)
        assert axes == {a for a, flag in zip(AXES, f"{i:03b}") if flag == "1"}, r
        sets.append(axes)
        corners.append(dict(name=name, proof=f"theorem {name} {cube[name]}", report=r))

    reviewer, _ = module("ReviewerTwo")
    assert set(reviewer) == {"i_divided_by_zero", "scenic_route", "same_proof", "any_two", "no_refunds"}
    # The supplied file leaves the inspection commands in a comment.
    requests = ["import ReviewerTwo"] + ["#print axioms ReviewerTwo." + k for k in reviewer]
    (root / "Flight.lean").write_text("\n".join(requests) + "\n", encoding="utf8")
    log = lean("-j2", "-DwarningAsError=true", "Flight.lean")
    controls = {}
    for key, decl in reviewer.items():
        r = lookup(log, "ReviewerTwo." + key)
        expected = set(AXES) if key in ("scenic_route", "same_proof") else set()
        assert dependencies(r) == expected, r
        controls[key] = dict(proof=f"theorem {key} {decl}", report=r)

    refund, _ = module("Refund")
    assert len(refund) == 7
    requests = ["import Refund"] + ["#print axioms ReviewerTwo." + k for k in refund]
    (root / "Appeal.lean").write_text("\n".join(requests) + "\n", encoding="utf8")
    log = lean("-j2", "-DwarningAsError=true", "Appeal.lean")
    appeal = {}
    for key, decl in refund.items():
        line = lookup(log, "ReviewerTwo." + key)
        assert dependencies(line) <= set(AXES)
        appeal[key] = dict(proof=f"theorem {key} {decl}", report=line)
    pairs = build_pairs(root)
    report = lean("-j2", "-DwarningAsError=true", "Pairs.lean")
    for k, pair in enumerate(pairs):
        i, j = divmod(k, 8)
        line = lookup(report, "Pair." + pair["name"])
        assert dependencies(line) == sets[i] | sets[j], line
        pair["report"] = line
    print("Eight exact axiom sets, twelve ReviewerTwo declarations and 64 ordered comparisons passed.")
    return dict(lean=version.split(",")[0].split("version ")[1],
                corners=corners, controls=controls, pairs=pairs, appeal=appeal)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="refresh the evidence in cube.html")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="axiom-cube-") as tmp:
        data = replay(Path(tmp))
    index = HERE / "cube.html"
    original = index.read_text(encoding="utf8")
    assert original.count(START) == 1
    before, rest = original.split(START)
    old, after = rest.split(END, 1)
    payload = json.dumps(data, ensure_ascii=False, indent=2).replace("<", r"\u003c")
    if args.write:
        index.write_text(before + START + "\n" + payload + "\n" + END + after,
                         encoding="utf8", newline="\n")
    elif old.strip() != payload:
        raise SystemExit("Embedded proofs differ. Inspect the sources before running with --write.")
    print("Embedded evidence SHA-256", hashlib.sha256(payload.encode()).hexdigest())


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    main()
