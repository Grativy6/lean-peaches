"""Run in a compiled Mathlib environment with Lean, leanexport, leanchecker and lean4lean."""

from pathlib import Path
import tempfile, os, subprocess, shutil, hashlib
from evidence import build_pairs
from triples import build_triples


def verify(root):
    here = Path(__file__).resolve().parent
    env = dict(os.environ)
    paths = [
        str(Path(x).resolve()) for x in env.get("LEAN_PATH", "").split(os.pathsep) if x
    ]
    env["LEAN_PATH"] = os.pathsep.join([str(root)] + paths)

    def run(*args, dest=None):
        p = subprocess.run(
            args,
            cwd=root,
            env=env,
            stdout=dest or subprocess.PIPE,
            text=True,
            encoding="utf-8",
            stderr=subprocess.STDOUT,
        )
        if p.returncode:
            if p.stdout:
                print(p.stdout[-1500:])
            p.check_returncode()
        return p.stdout or ""

    print(run("lean", "--version").strip())
    names = []
    modules = ["Giggle", "Cube", "OneReport", "SignedGap", "CircleOfGaps",
               "ReviewerTwo", "Pairs", "Refund", "PairCube",
               "TeamCube", "TripleCases", "Triples", "OnlySquare", "RingSeam", "LineSeam",
               "ThroughZero", "FirstOne"]
    build_pairs(root)
    build_triples(root)
    for mod in modules:
        generated = mod in ("Pairs", "Triples")
        src = (root if generated else here) / (mod + ".lean")
        if not generated:
            shutil.copyfile(src, root / src.name)
        namespace = {"Pairs": "Pair", "Refund": "ReviewerTwo", "FirstOne": "RefundSlip", "Triples": "Triple"}.get(mod, mod)
        names.extend(
            namespace + "." + s.split()[1]
            for s in src.read_text(encoding="utf8").splitlines()
            if s.startswith("theorem ")
        )
        run("lean", "-j2", "-DwarningAsError=true", "-o", src.stem + ".olean", src.name)
        print(mod, "compiled")
    (root / "Audit.lean").write_text(
        "".join("import " + m + "\n" for m in modules)
        + "".join("#print axioms " + n + "\n" for n in names)
    )
    log = run("lean", "-j2", "-DwarningAsError=true", "Audit.lean")
    axes = {"P": "propext", "C": "Classical.choice", "Q": "Quot.sound"}
    vertices = set()
    for n in names:
        line = next(v for v in log.splitlines() if v.startswith("'" + n + "' "))
        if "depends on axioms:" in line:
            deps = set(line.split("[")[1].split("]")[0].split(", "))
            assert deps <= set(axes.values())
        else:
            assert "does not depend on any axioms" in line
            deps = set()
        if n.startswith("Cube."):
            label = n.split(".")[1]
            theorem = "theorem " + label + " : (17 : Nat) / 0 = 0 :="
            assert theorem in (root / "Cube.lean").read_text(encoding="utf8")
            expected = set() if label == "bare" else {axes[k] for k in label}
            assert deps == expected, (n, deps, expected)
            vertex = frozenset(deps)
            assert vertex not in vertices
            vertices.add(vertex)
    assert len(vertices) == 2**len(axes)
    print("Same statement, all 8 distinct axiom subsets confirmed.")
    assert len(names) == 136 + 12 + 6 + 512 + 10 + 13 + 15 + 19 + 3
    print("Axiom audit", len(names), "passed. 150 named results plus 576 generated comparisons.")
    print(log.strip())
    proof = root / "Proof.ndjson"
    with proof.open("xb") as out:
        run("leanexport", *modules, "--", *names, dest=out)
    with proof.open("rb") as f:
        print("Proof SHA-256", hashlib.file_digest(f, "sha256").hexdigest())
    print(run("leanchecker", "--from-export", proof).strip())
    log = run("lean4lean", "-v", "--import", proof)
    checked = {
        x.split()[2] for x in log.splitlines() if x.startswith("adding thmDecl ")
    }
    assert set(names) <= checked
    print("lean4lean", log.splitlines()[-1])
    print(
        "Both checkers accepted all", len(names), "named results."
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python without -O")
    with tempfile.TemporaryDirectory(prefix="gap-circle-") as tmp:
        verify(Path(tmp))
