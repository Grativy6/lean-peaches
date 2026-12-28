"""Check a local Room A PEAR. Python 3.11+. No edits to the source directory."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import re
import shutil
import subprocess
import sys


def require(test, note):
    if not test:
        raise ValueError(note)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


LIBS = ""

def mathlib(recipe):
    """Use a compiled local checkout only for studies that name its revision."""
    global LIBS
    LIBS = ""
    if "mathlib" not in recipe:
        return
    paths = [Path(i).resolve() for i in os.environ.get("LEAN_PATH","").split(os.pathsep)
             if i and Path(i).is_dir()]
    core = next((p for p in paths if (p/"Mathlib/Analysis/InnerProductSpace/PiL2.olean").is_file()),None)
    require(core is not None, "Supply compiled Mathlib in LEAN_PATH. On Dust source ../claim-window-meaning/environment.sh from the shared desk.")
    rev = subprocess.check_output(["git","-C",str(core.parents[3]),"rev-parse","HEAD"],
               env=dict(os.environ,GIT_OPTIONAL_LOCKS="0",GIT_NO_LAZY_FETCH="1"),text=True).strip()
    require(rev==recipe["mathlib"],("Wrong Mathlib checkout",rev))
    LIBS = os.pathsep+os.pathsep.join(map(str,paths))
    print("Compiled Mathlib checkout",rev)


def command(d, *args, out=None, rejection=False, seconds=None):
    if seconds is None:
        seconds = 600 if LIBS else 300
    p = subprocess.run(args, cwd=d, stdout=out or subprocess.PIPE, stderr=subprocess.PIPE,
                       env=dict(os.environ, LEAN_PATH=str(d)+LIBS), timeout=seconds)
    msg = ((p.stdout or b"") + p.stderr).decode(errors="replace")
    if rejection:
        require(p.returncode != 0 and "error" in msg.lower(), (args, msg[-1000:]))
        return msg
    # Chair.Admitted is the original Lean gate predicate, not a Rocq admission.
    bad = re.search(r"(?i)warning[: ]|sorryAx",msg)
    if args[0] in ("rocq", "rocqchk"):
        bad = bad or re.search(r"(?i)\badmitted\b",msg)
    require(p.returncode == 0 and not bad,
            (args,p.returncode,bad and bad.group(),msg[-1000:]))
    return msg


def contract(folder, recipe):
    module = recipe["module"]
    read = lambda path: (folder / path).read_text(encoding="utf-8")
    for path, pin in recipe["inventory"].items():
        require(digest(folder / path) == pin, f"Changed review input {path}")
    pins = json.loads(read("pins.json"))
    for section, ext in (("lean", ".lean"), ("rocq", ".v")):
        for key in recipe[section]:
            require(re.fullmatch(r"\w+(?:/\w+)*",key) and (section=="lean" or "/" not in key),key)
            require(f"{section}/pinned/{key}{ext}" in pins, key)
    for path, info in pins.items():
        require(digest(folder / path) == info["sha256"], path)
    headers = read("common/Vocabulary.txt").removeprefix("[Lean]\n").split("[Rocq]\n")
    require(len(headers) == 2, "Expected both vocabularies")
    raw = read(f"common/{module}.terms")
    parts = re.split(r"(?m)^@@ (\w+)\n",raw)
    rows = dict(zip(parts[1::2],parts[2::2]))
    laws = [k for k in rows if k.endswith("Law")]
    require(parts[0] == "" and len(parts) == 1+2*len(rows) and laws, "Malformed common file")
    types = {}
    for lang, header, stem, suffix, ending in [
        ("lean", headers[0], "def", ".lean", "\n"),
        ("rocq", headers[1], "Definition", ".v", ".\n")]:
        body = read(f"{lang}/{module}{suffix}")
        pos = body.index(stem+" "+next(iter(rows))+" : ")
        require(body[:pos].rstrip() == header.rstrip(), f"{lang} vocabulary changed")
        for name, value in rows.items():
            heads = list(re.finditer(r"(?m)^"+stem+" "+name+r" : ([^\n]+) :=\n",body))
            require(len(heads)==1 and body[heads[0].end():].startswith(value+ending),
                    f"{lang} shared term drift: {name}")
            sig = heads[0][1].replace("->","→").replace("nat","Nat").replace("bool","Bool")
            if lang=="lean":
                types[name]=sig
            require(types[name]==sig, f"Type drift {name}")
        for law in laws:
            label = re.sub("([a-z])([A-Z])",r"\1_\2",law).lower()
            line = (f"theorem {label} : {law} := by" if lang=="lean"
                    else f"Theorem {label} : {law}.")
            require(body.splitlines().count(line) == 1, f"{lang} declaration {law}")
        print(lang, module, digest(folder/lang/(module+suffix)))
    print(f"PASS {len(rows)} shared terms, {len(laws)} named laws, {len(pins)} pinned files.")
    print("Inspect primitive meanings and the scope alongside the bodies.")


def lean_source_scan(code):
    """Conservative text check alongside the actual compiler and proof readers."""
    # Only whole-line comments and complete, unnested documentation blocks.
    # For example RingJob's coverage doc says that pasts must 'admit' a finish.
    text = re.sub(r"(?ms)^[ \t]*/-[-!](?=[ \t\n])(?:(?!/-|-/).)*-/[ \t]*$", "", code)
    text = re.sub(r"(?m)^[ \t]*--[^\n]*", "", text)
    return not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern)\b",text)


def controls(d, recipe, src):
    lean = src.suffix == ".lean"
    raw = src.read_text(encoding="utf-8")
    # Only a refusal inside a proof is a successful negative control.
    # In particular Rocq may meet a helper Lemma before the first Theorem.
    def in_proof(text, line):
        if not lean:
            before = "\n".join(text.splitlines()[:line])
            return before.rfind("\nProof.") > before.rfind("\nQed.")
        prefix = "\n".join(text.splitlines()[:line])
        decl = list(re.finditer(r"(?m)^(theorem|lemma|def|end) ",prefix))
        return bool(decl and decl[-1][1] in ("theorem","lemma") and
                    ":= by" in prefix[decl[-1].start():])
    scratch = d / ("Changed"+src.suffix)
    for name, old, new in recipe["controls"]:
        require(raw.count(old)==1, name)
        changed = raw.replace(old,new)
        scratch.write_text(changed, encoding="utf-8")
        args = ["lean",scratch.name] if lean else ["rocq","c","-q",scratch.name]
        err = command(d,*args,rejection=True)
        rows = re.findall(r"Changed\.lean:(\d+):" if lean else r'Changed\.v", line (\d+)',err)
        require(rows and in_proof(changed,int(rows[0])),(name,err[:650]))
        print("REJECT",name,"in proof section at line",rows[0])


def import_budgets(recipe):
    """Use a source study's explicit elaboration budget on named imports."""
    budgets = recipe.get("leanHeartbeats", {})
    require(isinstance(budgets, dict) and budgets.keys() <= set(recipe["lean"])
            and recipe["module"] not in budgets and
            all(type(limit) is int and limit > 0 for limit in budgets.values()),
            "Expected positive heartbeat counts on pinned Lean imports")
    return budgets


def lean(d, folder, recipe, dual, mutate):
    budgets = import_budgets(recipe)
    module = recipe["module"]
    print(command(d,"lean","--version").strip())
    old_names = set(recipe.get("olderLeanNames", []))
    require(old_names <= set(recipe["lean"]) and module not in old_names, "Deprecation setting must name a pinned import")
    legacy_focus = set(recipe.get("legacySeqFocus", []))
    require(legacy_focus <= set(recipe["lean"]) and module not in legacy_focus
            and (not legacy_focus or recipe.get("originalCheck")),
            "Legacy tactic formatting needs an original replay and named imports")
    for m in recipe["lean"]+[module]:
        src = (folder/"lean" if m==module else folder/"lean/pinned")/(m+".lean")
        code = src.read_text(encoding="utf-8")
        require(lean_source_scan(code), src)
        target = d/(m+".lean")
        target.parent.mkdir(parents=True,exist_ok=True)
        # Some 4.24 files define names now provided by Std. Preserve the
        # original and check an explicitly pinned verbatim selection as well.
        projected = recipe.get("verbatim",{}).get(m)
        if projected is None:
            shutil.copyfile(src,target)
        else:
            require(m != module and recipe.get("originalCheck"), "Missing whole-source replay")
            rows = src.read_bytes().splitlines(keepends=True)
            intervals = projected["lines"]
            require(all(1<=a<=b<=len(rows) for a,b in intervals) and
                    all(i[1]<j[0] for i,j in zip(intervals,intervals[1:])), "Invalid source selection")
            target.write_bytes(b"".join(b"".join(rows[a-1:b]) for a,b in intervals))
            require(digest(target)==projected["sha256"],"Selected lines changed")
            print("Verbatim selection for newer Lean",m,intervals,digest(target))
        flags = ["-s65536"] if recipe.get("deepStack") else []
        if m in budgets:
            print("Lean import budget",m,budgets[m])
            flags.append(f"-DmaxHeartbeats={budgets[m]}")
        if m in old_names:
            print("Pinned source with older Lean spellings:",m)
            flags.append("-Dlinter.deprecated=false")
        if m in legacy_focus:
            print("Original tactic formatting, unusedTactic and unnecessarySeqFocus off:",m)
            flags.extend(["-Dlinter.unusedTactic=false","-Dlinter.unnecessarySeqFocus=false"])
        command(d,"lean","-j2","-DwarningAsError=true",*flags,"-o",m+".olean",m+".lean")
    names = [module+"."+k for k in re.findall(r"(?m)^(?:theorem|lemma) (\w+)",code)]
    require(len(names)==len(set(names))==recipe["expected"]["lean"],names)
    audit = f"import {module}\n"
    # As on Room B's desk, inspect direct uses in the proof terms. Here check
    # each bridge in its declared client, including both sides of graph translations.
    bridges = recipe.get("bridges",{})
    if bridges:
        audit += "import Lean.Elab.Command\nimport Lean.Util.FoldConsts\nopen Lean\nrun_cmd do\n  let env ← getEnv\n"
    for client, deps in bridges.items():
        require(module+"."+client in names and deps,client)
        audit += f'  let some (.thmInfo th) := env.find? {chr(96)}{module}.{client} | throwError "client"\n'
        for dep in deps:
            require(re.fullmatch(r"[\w.]+",dep),dep)
            audit += f'  unless th.value.getUsedConstantsAsSet.contains {chr(96)}{dep} do throwError "{client} missing {dep}"\n'
    audit += "".join(f"#print axioms {name}\n" for name in names)
    (d/"Audit.lean").write_text(audit,encoding="utf-8")
    lines = command(d,"lean","-DwarningAsError=true","Audit.lean").splitlines()
    for name, line in zip(names,lines,strict=True):
        m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])",line)
        require(m and m[1]==name and (not m[2] or set(m[2].split(", ")) <=
                {"propext","Quot.sound","Classical.choice"}),line)
        if name.split(".")[-1] in recipe.get("leanClosed",[]):
            require(not m[2],line)
        if bridges:
            print(line)
    require({module+"."+k for k in recipe.get("leanClosed",[])}<=set(names),"Missing Lean target")
    if bridges:
        print("PASS Lean direct references by theorem",bridges)
    print("PASS Lean dependencies checked:",*names)
    if dual:
        nd = d/"terms.ndjson"
        with nd.open("xb") as f:
            command(d,"leanexport",module,"--",*names,out=f)
        stamp = digest(nd)
        # Large exact reductions may take longer to replay than to elaborate.
        # Limit the opt-in to the two readers of this same export.
        seconds = recipe.get("kernelSeconds")
        if seconds is not None:
            require(type(seconds) is int and 600 <= seconds <= 7200, "Invalid kernel time budget")
            print("Per-reader time limit in seconds", seconds)
        require("Lean default kernel accepts" in command(d,"leanchecker","--from-export",str(nd),seconds=seconds),stamp)
        msg = command(d,"lean4lean","-v","--import",str(nd),seconds=seconds)
        got = set(re.findall(r"adding thmDecl (\S+)",msg))
        require(set(names) <= got and digest(nd)==stamp, set(names)-got)
        print("PASS leanchecker and lean4lean on all selected names, export",stamp)
    if mutate:
        controls(d,recipe,src)


def rocq(d, folder, recipe, mutate):
    module = recipe["module"]
    print(command(d,"rocq","--version").strip())
    for m in recipe["rocq"]+[module]:
        src = (folder/"rocq" if m==module else folder/"rocq/pinned")/(m+".v")
        code = src.read_text(encoding="utf-8")
        require(not re.search(r"\b(Axioms?|Admit|Admitted|admit|Parameters?|Unsafe|Abort|native_compute)\b",code),src)
        shutil.copyfile(src,d/src.name)
        command(d,"rocq","c","-q",src.name)
    names = [module+"."+k for k in re.findall(r"(?m)^(?:Theorem|Lemma) (\w+)",code)]
    require(len(names)==len(set(names))==recipe["expected"]["rocq"],names)
    audit = f"Require {module}.\n"
    for name in names:
        audit += f'Goal True. Proof. idtac "ROOT {name}". exact I. Qed.\nPrint Assumptions {name}.\n'
    (d/"Audit.v").write_text(audit,encoding="utf-8")
    msg = command(d,"rocq","c","-q","Audit.v")
    reports = re.split(r'(?m)^ROOT ([\w.]+)\s*$',msg)
    exceptions = {module+"."+k for k in recipe.get("rocqClassic",[])}
    require(reports[1::2]==names and exceptions<=set(names) and not reports[0].strip(),msg)
    real = {module+"."+k for k in recipe.get("rocqReal",[])}
    undecided = {module+"."+k for k in recipe.get("rocqRealExtra",[])}
    readers = {module+"."+k for k in recipe.get("rocqRealDecoder",[])}
    classical_reals = {module+"."+k for k in recipe.get("rocqRealClassic",[])}
    decision_only = {module+"."+k for k in recipe.get("rocqRealDecisionOnly",[])}
    require(decision_only<=real and not decision_only & (classical_reals|readers|undecided),
            "Unexpected single real decision target")
    require(classical_reals <= real and not (classical_reals & readers), "Unexpected real/classical target")
    choices = {module+"."+k for k in recipe.get("rocqDescription",[])}
    require(undecided<=real<=set(names) and readers<=real and not real & exceptions and
            choices<=set(names) and not (choices & (real|exceptions)),
            "Unexpected Rocq assumption target")
    decoder = (" Description.constructive_definite_description : forall (A : Type) (P : A -> Prop), "
               "(exists ! x : A, P x) -> {x : A | P x}"
               r" Classical_Prop.classic : forall P : Prop, P \/ ~ P")
    real_decision = ("ClassicalDedekindReals.sig_forall_dec : forall P : nat -> Prop, "
        "(forall n : nat, {P n} + {~ P n}) -> {n : nat | ~ P n} + {forall n : nat, P n}")
    real_assumptions = (real_decision+
        " FunctionalExtensionality.functional_extensionality_dep : forall (A : Type) (B : A -> Type) "
        "(f g : forall x : A, B x), (forall x : A, f x = g x) -> f = g")
    extra = "ClassicalDedekindReals.sig_not_dec : forall P : Prop, {~ ~ P} + {~ P} "
    for name, record in zip(reports[1::2],reports[2::2],strict=True):
        want = (r'Axioms: Classical_Prop.classic : forall P : Prop, P \/ ~ P'
                if name in exceptions else "Closed under the global context")
        if name in choices:
            want = "Axioms:"+decoder
        if name in real:
            want = "Axioms: "+(extra if name in undecided else "")+(
                real_decision if name in decision_only else real_assumptions)
            if name in readers:
                want += decoder
            if name in classical_reals:
                want += r" Classical_Prop.classic : forall P : Prop, P \/ ~ P"
        require(" ".join(record.split())==want,(name,record))
    if recipe.get("rocqBytecode"):
        # Preserve recursive kernel checking while allowing vm_compute proofs
        # to be replayed by the checker's bytecode evaluator.
        msg = command(d,"rocqchk","-bytecode-compiler","yes","-m",module)
        require("Modules were successfully checked" in msg and
                all("checking cst:"+n in msg for n in names),"Missing Rocq targets")
        print("Rocq recursive bytecode replay:",module,
              next((line for line in msg.splitlines() if "total heap size" in line),""))
    else:
        command(d,"rocqchk","-silent",module)
    closed = [n for n in names if n not in (exceptions | real | choices)]
    if choices:
        print("Rocq description and classical logic:",decoder,"on",*sorted(choices))
    print("PASS rocqchk, closed under the global context:",*closed or ["(none)"])
    if real:
        if decision_only:
            print("Only",real_decision,"on",*sorted(decision_only))
        if real-decision_only:
            print("Rocq real assumptions",real_assumptions,"on",*sorted(real-decision_only))
        if undecided:
            print("Additional",extra,"on",*sorted(undecided))
        if readers:
            print("Additional",decoder,"on",*sorted(readers))
        if classical_reals:
            print("Additional Classical_Prop.classic on",*sorted(classical_reals))
    if exceptions:
        print("Classical_Prop.classic only:",*sorted(exceptions))
    if mutate:
        controls(d,recipe,src)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("kit",type=Path,nargs="?",default=Path(__file__).resolve().parent)
    ap.add_argument("--only",choices=["contract","lean","rocq"])
    ap.add_argument("--mutate",action="store_true")
    ap.add_argument("--dual",action="store_true")
    args = ap.parse_args()
    kit = args.kit.resolve()
    recipe = json.loads((kit/"recipe.json").read_bytes())
    contract(kit,recipe)
    if args.only in (None,"lean"):
        if recipe.get("originalCheck"):
            require(recipe["originalCheck"]=="original.py" and "original.py" in recipe["inventory"],
                    "Original replay script must be pinned")
            subprocess.run([sys.executable,"-B","original.py"],cwd=kit,check=True,timeout=360)
        mathlib(recipe)
        with TemporaryDirectory() as scratch:
            lean(Path(scratch),kit,recipe,args.dual,args.mutate)
    if args.only in (None,"rocq"):
        with TemporaryDirectory() as scratch:
            rocq(Path(scratch),kit,recipe,args.mutate)
    if args.only is None and (kit/"check.py").exists():
        commandline = [sys.executable,"-B","check.py"]
        subprocess.run(commandline,cwd=kit,check=True,timeout=120)


if __name__ == "__main__":
    main()
