"""Replay this one chapter. Use Python 3.11+, Lean 4 and a compiled Mathlib."""
from hashlib import file_digest, sha256
from pathlib import Path
import os
import re
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
MODULE = "CollisionRing"
SOURCE = HERE / (MODULE + ".lean")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def verify(dest):
    env = os.environ.copy()
    deps = [str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
    env["LEAN_PATH"] = os.pathsep.join([str(dest), *deps])

    def run(*cmd, out=None):
        result = subprocess.run(cmd, cwd=dest, env=env, stdout=out or subprocess.PIPE,
                                text=True, encoding="utf-8")
        if result.returncode and result.stdout:
            print(result.stdout[-2000:])
        result.check_returncode()
        return result.stdout or ""

    print(run("lean", "--version").strip())
    data = SOURCE.read_bytes()
    text = data.decode("utf-8")
    names = [MODULE + "." + n for n in re.findall(r"^theorem (\w+)", text, re.M)]
    assert len(names) == len(set(names)) == 43
    assert text.count("namespace ") == 1
    code = re.sub(r"/-.*?-/", "", text, flags=re.S)
    assert not re.search(r"\b(axiom|sorry|admit|unsafe|native_decide)\b", code)
    (dest / SOURCE.name).write_bytes(data)
    print("Source SHA-256", sha256(data).hexdigest())
    lean = ["lean", "-j2", "-DautoImplicit=false", "-DwarningAsError=true"]
    run(*lean, "-o", MODULE + ".olean", SOURCE.name)
    report = dest / "Audit.lean"
    report.write_text(f"import {MODULE}\n" + "".join(f"#print axioms {n}\n" for n in names)
                      + "".join(f"#check {MODULE}.{n}\n" for n in [
                          "exact_locus", "checks_iff", "every_point", "exactly_one",
                          "exactly_one_pair", "parameterize", "depth_one", "depth_with_up"]),
                      encoding="utf-8")
    audit = run(*lean, report.name)
    for n in names:
        record = next(x for x in audit.splitlines() if x.startswith("'"+n+"' "))
        if "depends on axioms:" in record:
            assert set(record.split("[")[1].split("]")[0].split(", ")) <= ALLOWED, record
        else:
            assert "does not depend on any axioms" in record, record
    print(audit.strip())
    print("Axiom audit passed for", len(names), "named theorems.")
    proof = dest / "Proof.ndjson"
    with proof.open("xb") as stream:
        run("leanexport", MODULE, "--", *names, out=stream)
    with proof.open("rb") as stream:
        print("Proof SHA-256", file_digest(stream, "sha256").hexdigest())
    print(run("leanchecker", "--from-export", proof).strip())
    audit2 = run("lean4lean", "-v", "--import", proof)
    seen = {s.split()[2] for s in audit2.splitlines() if s.startswith("adding thmDecl ")}
    assert set(names) <= seen, set(names) - seen
    print("lean4lean", audit2.splitlines()[-1])
    print("Both checkers accepted all", len(names), "named theorems.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python without -O.")
    with tempfile.TemporaryDirectory(prefix="collision-ring-") as tmp:
        verify(Path(tmp))
