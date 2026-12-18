"""Run the isolated Lean 4.19.0 study with a built Mathlib on LEAN_PATH.
Copy source only into a fresh directory. No calls to a model or service.
"""
from pathlib import Path
import os, subprocess, tempfile, re

ROOT = Path(__file__).resolve().parent
FLOOR = ["HistorySimplex", "Diagonal", "HiddenSimplex", "PairSums",
         "GeometricParity", "OneLie", "MixedRecovery"]
FAMILIES = [
    ("ReplayPairs", ["PairStretch", "Comparison"]),
    ("ReplayEight", ["EightReadings", "EightGeometry", "EightMinimum", "PairBudget"]),
    ("ReplayQuestions", ["Question", "TwoStories", "Tags", "QuestionCost", "Separated"]),
]


def main():
    with tempfile.TemporaryDirectory(prefix="peaches-handoff-") as tmp:
        root = Path(tmp)
        env = dict(os.environ)
        paths = [str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
        env["LEAN_PATH"] = os.pathsep.join([tmp]+paths)

        def run(*cmd):
            result = subprocess.run(["lean", *cmd], cwd=root, env=env, encoding="utf-8",
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if result.returncode:
                print(result.stdout)
                result.check_returncode()
            return result.stdout

        print(run("--version").strip(), flush=True)
        for f in ROOT.glob("*.lean"):
            (root/f.name).write_text(f.read_text(encoding="utf-8"), encoding="utf-8")
        drivers = {n:["Replay.lean" if n == "HistorySimplex" else "Replay"+n+".lean"] for n in FLOOR}
        drivers["HiddenSimplex"] = ["ReplayHidden.lean"]
        for replayer, modules in FAMILIES:
            for n in modules:
                drivers[n] = [replayer+".lean",n]
        total = 0
        for n in drivers:
            source = (root/(n+".lean")).read_text(encoding="utf-8")
            run("-j3","-DwarningAsError=true","-o",n+".olean",n+".lean")
            print("Compiled",n,flush=True)
            log = run("-j3","-DwarningAsError=true","--run",*drivers[n])
            print(log,end="",flush=True)
            called = set(re.findall(r"^Checked ([\w.]+)", log, re.M))
            if not called:
                raise ValueError("No declarations checked for " + n)
            names = {x.split(".")[-1] for x in called}
            declared = set(re.findall(r"^theorem (\w+)",source,re.M))
            if names != declared:
                raise ValueError(f"{n} theorem list disagrees with replay: {names ^ declared}")
            total += len(called)
        print("Total named results checked",total)

if __name__ == "__main__":
    main()
