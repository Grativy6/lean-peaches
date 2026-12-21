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
    local = (here/'modules.txt').read_text(encoding='utf8').splitlines()
    assert set(local)=={p.name for p in here.glob('*.lean')}
    assert len(local)==len(set(local))
    selected=local
    if sys.argv[1:] == ['--direct']:
        selected=['PaceGap.lean','SeedPrice.lean','OneBit.lean','Duration.lean']
    elif sys.argv[1:] not in ([], ['--together']):
        raise SystemExit('Choose --direct, --together or no flag.')
    other=here.parent/'room-b'
    if not other.is_dir():
        raise FileNotFoundError('Keep the sibling room-b directory with this study.')
    pins=dict(line.split()[::-1] for line in (here/'room-b.sha256').read_text().splitlines())
    dirs=[here,other]+[here.parent/x for x in ('hidden-rings','clock-handoff','ring-handoff','quiet-vote','clock-weights')]
    blocked={'Comparison','Benchmark','OneSpare','Deadline','ArithmeticOnly'}
    if sys.argv[1:]==['--direct']:
        dirs=[here,here.parent/'clock-weights',here.parent/'quiet-vote']
        blocked.update(['PaceMeaning','PaceBridge','LeverLabel','PhaseCost','StartDate'])
    elif sys.argv[1:]==['--together']:
        selected=list(local)
        for folder in dirs[1:]:
            selected.extend(x for x in (folder/'modules.txt').read_text(encoding='utf8').splitlines()
                            if Path(x).stem not in blocked)
    sources={}
    def visit(mod):
        if mod in sources or mod.startswith('Mathlib.'):
            return
        if mod in blocked:
            raise ValueError('Outside this proof run: '+mod)
        paths=[base/(mod+'.lean') for base in dirs if (base/(mod+'.lean')).is_file()]
        if len(paths)!=1:
            raise ValueError('Missing or ambiguous module: '+mod)
        src=paths[0]
        if src.parent == other:
            assert hashlib.sha256(src.read_bytes()).hexdigest() == pins[src.name],src.name
        for line in src.read_text(encoding='utf8').splitlines():
            if line.startswith('import '):
                for dep in line.split()[1:]:
                    visit(dep)
        sources[mod]=src
    for item in selected:
        visit(Path(item).stem)
    modules=list(sources)
    if sys.argv[1:]==["--together"]:
        assert {s.name for s in sources.values() if s.parent == other} == set(pins)
    print('Pinned Room B imports',sum(p.parent==other for p in sources.values()))
    for mod,src in sources.items():
        shutil.copyfile(src, root / src.name)
        doc=src.read_text(encoding='utf8').splitlines()
        assert [v for v in doc if v.startswith('namespace ')]==['namespace '+mod]
        names.extend(
            mod + "." + s.split()[1]
            for s in src.read_text(encoding="utf8").splitlines()
            if s.startswith("theorem ")
        )
        run("lean", "-j2", "-DwarningAsError=true", "-o", mod + ".olean", src.name)
        print(mod, "compiled")
    shutil.copyfile(here/"checks"/"RuleAudit.lean",root/"RuleAudit.lean")
    print(run("lean","-j2","-DwarningAsError=true","RuleAudit.lean").strip())
    # Executable controls are separate from the exported theorems.
    # A fresh population at j=1 is blocked by the bit. There are no
    # armed nonconstant pairs yet, so the ungated list test is vacuous.
    from fractions import Fraction
    shutil.copyfile(here/"checks"/"RunSwitch.lean",root/"RunSwitch.lean")
    data=run("lean","-j2","-DwarningAsError=true","--run","RunSwitch.lean")
    rows=data.splitlines()
    assert len(rows)==99
    for j,row in enumerate(rows,1):
        tests=(Fraction(f,r)!=Fraction(f+1,j+1)
               for f in range(1,j) for r in range(f,j+1))
        expected=str(all(tests)).lower()
        assert row == f"{j},{j},{expected},{expected},false",row
    print("99 occupied tables matched exact rational comparisons, reordered lists, duplicates and both bit values.")
    print('Switch output SHA-256',hashlib.sha256(data.encode()).hexdigest())
    assert len(names)==len(set(names))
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
    print("Pace named results",sum(n.split(".")[0]+".lean" in local for n in names))
    for folder in dirs:
        print(folder.name, sum(sources[n.split('.')[0]].parent==folder for n in names),'named results')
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
    with tempfile.TemporaryDirectory(prefix="deadline-proof-") as tmp:
        verify(Path(tmp))
