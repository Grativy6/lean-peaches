import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

import worksheet as w


class WorksheetTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.command = w.engine(os.environ.get("CLEAN_PEACHES_READER"), [])

    def request(self, key, args):
        return json.dumps(
            {
                "profile": "clean-peaches.consult/1",
                "question": key,
                "checkpoint": "changes",
                "inputs": args,
            }
        ).encode()

    def test_actual_columns_drive_the_edit(self):
        raw = self.request("row.bundles", ["2", "7", "-1", "11"])
        form = w.describe(self.command, raw)
        self.assertEqual(
            form["current"]["columns"][1],
            {"column": 2, "coefficient": "-1", "length": "11"},
        )
        inp = w.read_json(b'{"field":"coordinate","column":2,"new_length":12}')
        self.assertEqual(w.arguments(form, inp), ["coordinate", "2", "12"])
        with self.assertRaisesRegex(ValueError, "different original"):
            w.arguments(form, dict(inp, on=w.digest(raw + b" ")))
        for change in (
            dict(inp, column="0"),
            dict(inp, column=True),
            dict(inp, value="13"),
            dict(inp, new_length="2.5"),
        ):
            with self.assertRaises(ValueError):
                w.arguments(form, change)

    def test_distinction_and_exact_numbers_cross_a_second_edit(self):
        raw = b'{"profile":"clean-peaches.consult/1","question":"fibre.address","inputs":["new","2","1"],"terms":{"price":1234567891234567.0000000000001,"share":null}}'
        f = w.describe(self.command, raw)
        self.assertIsNone(f["current"]["weight"])
        edit = w.arguments(
            f, w.read_json(b'{"field":"measure","old_hook":1,"weight":3.50}')
        )
        self.assertEqual(edit, ["measure", "1", "7/2"])
        changed = w.read_json(
            w.invoke(self.command, raw, "--json", "--change", "-", *edit)
        )
        another = w.compact(changed["after"]["request"]).encode()
        self.assertIn(b"1234567891234567.0000000000001", another)
        self.assertIsNone(
            w.read_json(another)["derivation"]["earlier_context"][0]["fields"]["terms"][
                "share"
            ]
        )
        self.assertEqual(w.describe(self.command, another)["current"]["weight"], "7/2")
        with self.assertRaisesRegex(ValueError, "Repeated"):
            w.read_json(b'{"field":0,"field":1}')

    def test_caller_supplies_an_independent_edit_for_verification(self):
        script = str(Path(w.__file__))
        raw = self.request("fibre.address", ["old", "6", "-2", "6=5"])
        with TemporaryDirectory() as d:
            request = Path(d) / "original.json"
            request.write_bytes(raw)
            receipt = Path(d) / "received.json"

            def call(edit, *more):
                return subprocess.run(
                    [sys.executable, script, str(request), "--apply", "-", *more],
                    input=json.dumps(edit).encode(),
                    capture_output=True,
                )

            a = {"field": "shift", "new_shift": 1}
            ok = call(a)
            self.assertEqual(ok.returncode, 0, ok.stderr)
            receipt.write_bytes(ok.stdout)
            self.assertEqual(call(a, "--verify", str(receipt)).returncode, 0)
            self.assertNotEqual(
                call(dict(a, new_shift=2), "--verify", str(receipt)).returncode, 0
            )
            data = json.loads(ok.stdout)
            data["after"]["work"]["mass"] = "0"
            receipt.write_text(json.dumps(data))
            self.assertNotEqual(call(a, "--verify", str(receipt)).returncode, 0)
            self.assertEqual(request.read_bytes(), raw)


if __name__ == "__main__":
    unittest.main()
