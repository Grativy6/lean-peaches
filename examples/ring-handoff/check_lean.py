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
    inventory = (here / 'modules.txt').read_text(encoding='utf8').splitlines()
    assert set(inventory) == {f.name for f in here.glob('*.lean')}
    assert len(set(inventory)) == len(inventory)
    sources = {Path(p).stem:here / p for p in inventory}
    selected = inventory
    if sys.argv[1:] == ['--direct']:
        selected = ['RingJob.lean','Selection.lean','Travel.lean','First.lean']
    elif sys.argv[1:]:
        raise SystemExit("The only optional flag is --direct.")
    ordered = []
    for name in selected:
        src = here / name
        for line in src.read_text(encoding='utf8').splitlines():
            if line.startswith('import '):
                dep = line[7:].strip()
                assert dep.startswith('Mathlib.') or dep in ordered, (name,dep)
        ordered.append(src.stem)
    modules = ordered
    for mod in modules:
        src = sources[mod]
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
    print(log.strip())
    if not sys.argv[1:]:
        control = str(here / 'control.py')
        print(run(sys.executable, "-B", control).strip())
        (root/'input.txt').write_text(run(sys.executable, "-B", control, "--sample"),encoding='utf8')
        shutil.copyfile(here/'checks'/'Cases.lean',root/'Cases.lean')
        data = run("lean", "-j2", "-DwarningAsError=true", "--run", "Cases.lean", "input.txt")
        (root/'observed.psv').write_text(data,encoding='utf8')
        print(run(sys.executable, "-B", control, "--compare", "observed.psv").strip())
        stamp = hashlib.sha256(data.encode('utf8')).hexdigest()
        assert stamp == (here/'checks'/'cases.sha256').read_text(encoding='utf8').strip()
        print('Cases SHA-256', stamp)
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
    with tempfile.TemporaryDirectory(prefix="ring-handoff-") as tmp:
        verify(Path(tmp))
