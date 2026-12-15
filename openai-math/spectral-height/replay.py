"""Replay this chapter with Mathlib only. No copy of openai/math is needed."""
from pathlib import Path
import os
import subprocess
import sys
import tempfile

CHAPTER = Path(__file__).resolve().parent
PROJECT = CHAPTER.parent
ROOT = PROJECT.parent
SOURCES = [
    (ROOT, "examples.spectral.Contact"),
    (ROOT, "examples.spectral.Audit"),
    (CHAPTER, "AtTwo"),
    (CHAPTER, "DoubleContact"),
]


def main():
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env["ELAN_TOOLCHAIN"] = (PROJECT / "lean-toolchain").read_text().strip()
    env.setdefault("LEAN_NUM_THREADS", "2")
    command = ["lake", "env", sys.executable, "-c", "import os; print(os.environ['LEAN_PATH'])"]
    paths = subprocess.check_output(command, cwd=PROJECT, text=True, env=env).strip()
    with tempfile.TemporaryDirectory(prefix="spectral-") as tmp:
        env["LEAN_PATH"] = os.pathsep.join((tmp, paths))
        names = []
        for base, name in SOURCES:
            stem = Path(*name.split("."))
            output = Path(tmp) / stem.with_suffix(".olean")
            output.parent.mkdir(parents=True, exist_ok=True)
            source = base / stem.with_suffix(".lean")
            print("Checking", source.relative_to(ROOT), flush=True)
            subprocess.run(["lean", "--root=" + str(base), "-DautoImplicit=false",
                            "-DwarningAsError=true", "-DmaxHeartbeats=4000000",
                            "-o", output, source], cwd=PROJECT, env=env, check=True)
            names.append(name)
        subprocess.run(["leanchecker", "--verbose", *names], cwd=tmp, env=env, check=True)
    print("Replayed all four modules.")


if __name__ == "__main__":
    main()
