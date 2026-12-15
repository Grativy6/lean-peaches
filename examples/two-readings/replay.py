"""Replay the named results and compare Lean's four rows with the reader fixture."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
NAMES = """equal_notes split_notes same_transcript hidden_source shared_node
ledger_echo earns_yes missing_link no_translation one_bit_short sample_results""".split()
THEOREMS = ["TwoReadings." + name for name in NAMES]


def replay():
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        env = dict(os.environ, LEAN_PATH=tmp)

        def run(*args, cwd=work, stdout=None):
            return subprocess.run(args, cwd=cwd, env=env, check=True, stdout=stdout).stdout

        run("lean", "-DwarningAsError=true", "-o", work / "TwoReadings.olean",
            "TwoReadings.lean", cwd=HERE)
        raw = run("lean", "--run", "TwoReadings.lean", cwd=HERE, stdout=subprocess.PIPE)
        if json.loads(raw) != json.loads((HERE / "board.json").read_bytes()):
            raise ValueError("Lean rows differ from board.json")
        (work / "Audit.lean").write_text("import TwoReadings\n" + "".join(
            f"#print axioms {decl}\n" for decl in THEOREMS), encoding="utf-8")
        run("lean", "Audit.lean")
        # Use the same selected export in both checkers. Neither needs the
        # other's object-file layout. No prebuilt math library is required.
        with (work / "selected.ndjson").open("wb") as sink:
            run("leanexport", "TwoReadings", "--", *THEOREMS, stdout=sink)
        run("leanchecker", "--from-export", "selected.ndjson")
        result = run("lean4lean", "-v", "--import", "selected.ndjson", stdout=subprocess.PIPE)
        lines = result.decode().splitlines()
        for decl in THEOREMS:
            if "adding thmDecl " + decl not in lines:
                raise ValueError(f"Missing from Lean4Lean replay: {decl}")
        print(lines[-1])
        print(f"Both checkers accepted {len(THEOREMS)} named results. All four rows match.")


if __name__ == "__main__":
    replay()
