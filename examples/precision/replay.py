"""Compile and replay the chapter in a private scratch directory. See MAP.md."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BASE = ["CleanPeaches.Translation.Receipts", "CleanPeaches.Translation.Permits"]
CORE = ["CleanPeaches.Translation.Precision", "Timing", "FortyTwo", "Signs", "Upper29"]
PRIME = ("Quiet Next24 Patterns Capacity Delay Tags Selector Square Clone Integer Threshold27 "
         "Answers27 Noise27 Schedule27 Limits Diagonal27 Check27 At9239 Resolution").split()
PAIR = "Erase29 Pack29 Supply29 Read29".split()
INTERFACE = "APCILeanAudit.Interface"
DIGEST = "94a81ed49c32457bf40404200f8632edee1bee1784080efbaa0ae02c244f7ab4"
FLAGS = ["--root=.", "-j1", "--tstack=400000", "-DautoImplicit=false",
         "-DrelaxedAutoImplicit=false", "-DmaxHeartbeats=4000000", "-DmaxSynthPendingDepth=3"]


def need(test, reason):
    if not test:
        raise ValueError(reason)


def source(module):
    if module.startswith("CleanPeaches."):
        return ROOT / Path(*module.split(".")).with_suffix(".lean")
    folder = "prime" if module in PRIME else "ledger" if module in PAIR + ["Upper29"] else ""
    return HERE / folder / (module + ".lean")


def claims(text):
    ns, = re.findall(r"^namespace ([\w.]+)", text, re.M)
    return [ns+"."+n for n in re.findall(r"^(?:theorem|lemma) ([\w.]+)", text, re.M)]


def environment(tmp):
    env = dict(os.environ, ELAN_TOOLCHAIN=(ROOT/"lean-toolchain").read_text().strip(),
               LEAN_NUM_THREADS="1")
    if not env.get("LEAN_PATH"):
        env["LEAN_PATH"] = sp.check_output(
            ["lake", "env", "python3", "-c", "import os;print(os.environ['LEAN_PATH'])"],
            cwd=ROOT, env=env, text=True).strip()
    entries = [str(Path(p).resolve()) for p in env["LEAN_PATH"].split(os.pathsep) if p]
    env["LEAN_PATH"] = os.pathsep.join([str(tmp), *entries])
    return env


def replay(work, env, core, apci, both):
    def run(*cmd, **kwargs):
        return sp.run(cmd, cwd=work, env=env, check=True, **kwargs)

    def output(*cmd, **kwargs):
        return run(*cmd, stdout=sp.PIPE, text=True, **kwargs).stdout

    print(output("lean", "--version").strip(), flush=True)
    files = BASE + CORE
    if apci:
        files += [INTERFACE, "BridgeAPCI"]
    if not core:
        files += PRIME + PAIR + ["Cancellation"]
    keys, light = [], []
    for n in files:
        text = (apci if n == INTERFACE else source(n)).read_text(encoding="utf-8")
        if n == INTERFACE:
            need(sha256(text.encode()).hexdigest() == DIGEST, "Unexpected APCI edition")
        file = Path(*n.split(".")).with_suffix(".lean")
        (work/file).parent.mkdir(parents=True, exist_ok=True)
        (work/file).write_text(text, encoding="utf-8")
        print("Compiling", n, flush=True)
        flags = [] if n == INTERFACE else ["-DwarningAsError=true"]
        run("lean", *FLAGS, *flags, "-o", file.with_suffix(".olean"), file)
        if n not in BASE + [INTERFACE]:
            keys.extend(claims(text))
            if n in CORE + ["BridgeAPCI"]:
                light.extend(claims(text))
    expected = (23 if core else 137) + (3 if apci else 0)
    need(len(keys) == len(set(keys)) == expected, ("claim inventory", len(keys), expected))
    top = "PrecisionChecks"
    imports = "".join(f"import {n}\n" for n in files)
    audit = imports + "".join(f"#print axioms {n}\n" for n in keys)
    report = output("lean", *FLAGS, "-DwarningAsError=true", "--stdin", input=audit)
    seen = re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", report)
    need([n for n,_ in seen] == keys, "Missing axiom result")
    for name, deps in seen:
        need(set(filter(None, deps.split(", "))) <= {"propext","Quot.sound","Classical.choice"}, name)
    print("Axioms checked", len(keys), flush=True)
    log = output("leanchecker", "--verbose", *files)
    checked = [x[10:] for x in log.splitlines() if x.startswith("replaying ")]
    need(sorted(checked) == sorted(files), "Incomplete module replay")
    print("Module replays", len(checked), flush=True)
    if both:
        # Only the independent, small clients go into the second checker.
        mods = BASE + CORE + ([INTERFACE,"BridgeAPCI"] if apci else [])
        (work/(top+".lean")).write_text("".join(f"import {n}\n" for n in mods),encoding="utf-8")
        run("lean", *FLAGS, "-o", top+".olean", top+".lean")
        export = work/"small.ndjson"
        with export.open("wb") as out:
            run("leanexport", top, "--", *light, stdout=out)
        run("leanchecker","--from-export",export)
        second = output("lean4lean","-v","--import",export)
        need({"adding thmDecl "+n for n in light} <= set(second.splitlines()), "lean4lean inventory")
        print("Both checkers accepted the small export", len(light), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--core",action="store_true",help="omit the chapters that import the RH development")
    p.add_argument("--both",action="store_true",help="also check a small export using lean4lean")
    p.add_argument("--apci",type=Path,metavar="INTERFACE",help="include the optional original APCI interface")
    a = p.parse_args()
    with tempfile.TemporaryDirectory(prefix="precision-") as tmp:
        w = Path(tmp)
        replay(w,environment(w),a.core,a.apci.resolve() if a.apci else None,a.both)
