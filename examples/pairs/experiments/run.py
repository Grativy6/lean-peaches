"""Replay a numerical companion from its own directory, in temporary storage."""
from pathlib import Path
import hashlib
import json
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def replay(name):
    if name not in {p.parent.name for p in HERE.glob("*/inputs.json")}:
        raise ValueError("Choose the folder name printed on the card")
    src = HERE / name
    pins = json.loads((src / "inputs.json").read_bytes())
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp).resolve()
        d = root / name
        shutil.copytree(src, d)
        shutil.copyfile(HERE / "compare.py", root / "compare.py")
        # Some controls also consume the original canonical table. Recreate the
        # candidate with Rust, then check its pre-recorded hash before use.
        if "results/rows.txt" in (d / "check.py").read_text(encoding="utf-8"):
            binary = root / "rows"
            subprocess.run(["rustc", "--edition=2021", "-Dwarnings", "-C", "overflow-checks=yes",
                            str(d/"reader.rs"), "-o", str(binary)], cwd=root, check=True)
            records = subprocess.check_output([binary], cwd=root, timeout=120)
            rows = sorted(tuple(map(int,s.split())) for s in records.splitlines())
            canonical = "".join(" ".join(map(str,t)) + "\n" for t in rows).encode("ascii")
            if hashlib.sha256(canonical).hexdigest() != pins["digest"] or len(rows)!=pins["row_count"]:
                raise ValueError("Generated rows disagree with the saved return")
            (d/"results/rows.txt").write_bytes(canonical)
        subprocess.run([sys.executable,"-B","check.py"], cwd=d, check=True, timeout=480)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Run with one experiment folder name, for example reissue")
    replay(sys.argv[1])
