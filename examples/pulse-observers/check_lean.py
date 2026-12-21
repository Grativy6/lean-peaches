"""Run in a compiled Mathlib environment with Lean, leanexport, leanchecker and lean4lean."""

from pathlib import Path
import tempfile, sys, os, subprocess, shutil, hashlib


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
    order = (here / 'modules.txt').read_text(encoding='utf8').splitlines()
    modules = [Path(p).stem for p in order]
    assert len(modules) == len(set(modules)) == len(list(here.glob('*.lean'))) + len(list((here/'prior').glob('*.lean')))
    inherited = 0
    for rel,mod in zip(order,modules):
        src = here / rel
        if rel.startswith('prior/'):
            inherited += len([x for x in src.read_text(encoding="utf8").splitlines() if x.startswith("theorem ")])
        shutil.copyfile(src, root / src.name)
        names.extend(
            mod + "." + s.split()[1]
            for s in src.read_text(encoding="utf8").splitlines()
            if s.startswith("theorem ")
        )
        run("lean", "-j2", "-DwarningAsError=true", "-o", mod + ".olean", src.name)
        print(mod, "compiled")
    (root / "Audit.lean").write_text(
        "".join("import " + m + "\n" for m in modules)
        + "".join("#print axioms " + n + "\n" for n in names)
    )
    log = run("lean", "-j2", "-DwarningAsError=true", "Audit.lean")
    for n in names:
        line = next(v for v in log.splitlines() if v.startswith("'" + n + "' "))
        if "depends on axioms:" in line:
            assert set(line.split("[")[1].split("]")[0].split(", ")) <= {
                "propext",
                "Classical.choice",
                "Quot.sound",
            }
        else:
            assert "does not depend on any axioms" in line
    print("Axiom audit", len(names), "passed.")
    script = here / "checks" / "Table.lean"
    shutil.copyfile(script, root / script.name)
    table = run("lean", "-j2", "-DwarningAsError=true", "--run", script.name)
    assert table.splitlines() == (here / "checks" / "atlas.psv").read_text(encoding="utf8").splitlines()
    print("All", len(table.splitlines()), "planner words agree with checks/atlas.psv.")
    print(inherited, "inherited results and", len(names)-inherited, "results in this chapter")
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
        "Both checkers accepted all", len(names), "named results including the previous modules."
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python without -O")
    with tempfile.TemporaryDirectory(prefix="pulse-observers-") as tmp:
        verify(Path(tmp))
