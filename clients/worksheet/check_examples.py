"""Run the concrete observation bridge against independent edits and one contrary claim."""

import os
from pathlib import Path
import subprocess
import tempfile

import lean_observation as lean
import worksheet as w


CASES = [
    ("row.bundles", ["3", "8", "-2", "10"], ["coordinate", "2", "12"]),
    ("row.bundles", ["-1", "4", "3", "6"], ["coefficient", "1", "2"]),
    ("row.bundles", ["0", "0", "1", "4"], ["coordinate", "2", "2"]),
    ("row.slope", ["9", "-4", "17"], ["new-reading", "15"]),
    ("row.slope", ["3", "0", "3"], ["new-reading", "3"]),
    ("row.slope", ["3", "-6", "6"], ["new-reading", "15"]),
    ("fibre.address", ["new", "-1", "-4", "2=7", "-1=0"], ["measure", "3", "7/2"]),
    ("fibre.address", ["old", "-3", "2", "-3=8", "5=1/2"], ["unmeasure", "-3"]),
    ("fibre.address", ["new", "4", "2", "2=1"], ["unmeasure", "2"]),
    ("box.scale-reading", ["3", "2", "3"], ["at-most", "5"]),
    ("box.scale-reading", ["2", "3/2", "at-most", "9"], ["exact", "10/3"]),
    ("ideal.allowance", ["5", "2"], ["coordinates", "3"]),
]


def main():
    command = w.engine(os.environ.get("CLEAN_PEACHES_READER"), [])
    header = (
        "import CleanPeaches.Translation\nimport Mathlib.Tactic\nopen CleanPeaches\n"
    )
    examples = []
    for i, (key, inputs, edit) in enumerate(CASES):
        ticket = w.compact(
            {"profile": "clean-peaches.consult/1", "question": key, "inputs": inputs}
        ).encode()
        report = w.read_json(
            w.invoke(command, ticket, "--json", "--change", "-", *edit)
        )
        before, after = report["before"]["work"], report["after"]["work"]
        proof = lean.claims(key, inputs, edit, before, after)
        examples.append(f"namespace Check{i}\n{proof}\nend Check{i}\n")
        if i == 0:
            wrong = lean.claims(key, inputs, edit, before, dict(after, reading="98765"))
    with tempfile.TemporaryDirectory(prefix="peaches-worksheet-tests-") as d:
        path = Path(d) / "Examples.lean"
        path.write_text(header + "\n".join(examples), encoding="utf-8")
        subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", str(path)],
            cwd=w.ROOT,
            check=True,
        )
        path.write_text(header + wrong, encoding="utf-8")
        rejected = subprocess.run(
            ["lake", "env", "lean", str(path)], cwd=w.ROOT, capture_output=True
        )
        if (
            rejected.returncode == 0
            or b"is false" not in rejected.stdout + rejected.stderr
        ):
            raise SystemExit("The control must fail on its incorrect row reading.")
    # A recipient can run the same worksheet against a conditional state packet.
    from receipt_worksheet import certify

    state_examples = w.ROOT / "examples/receipts/states"
    packet = (state_examples / "open-roster.json").read_bytes()
    action = w.read_json((state_examples / "subtract-four.json").read_bytes())
    form = w.describe(command, packet)
    edit = w.arguments(form, action)
    reply = w.invoke(command, packet, "--json", *edit)
    certify(w.ROOT, packet, reply, form, action, edit)
    print("Lean checked the two alternatives of the open-roster edit.")
    print(
        f"Lean checked {len(CASES)} edited worksheets and rejected the incorrect row reading."
    )


if __name__ == "__main__":
    main()
