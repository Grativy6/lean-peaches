import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import worksheet as w


class NamedReceiptsTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.command = w.engine(os.environ.get("CLEAN_PEACHES_READER"), [])
        cls.examples = w.ROOT / "examples/receipts"
        cls.kit = cls.examples / "states"

    def ask(self, raw, field="read-state", state="ash", question="x-even", **kw):
        f = w.describe(self.command, raw)
        edit = w.arguments(
            f, dict(field=field, state=state, question=question, on=f["on"], **kw)
        )
        return w.invoke(self.command, raw, "--json", *edit)

    def test_all_four_original_replies_have_their_original_bytes(self):
        for stem in ("open", "forced", "same-answer"):
            raw = (self.kit / (stem + ".json")).read_bytes()
            self.assertEqual(
                self.ask(raw), (self.kit / (stem + ".reply.json")).read_bytes()
            )
        self.assertEqual(
            self.ask(
                (self.kit / "forced.json").read_bytes(), "subtract-from-y", amount="4"
            ),
            (self.kit / "forced.edit.json").read_bytes(),
        )
        answer = json.loads(self.ask((self.kit / "same-answer.json").read_bytes()))
        self.assertEqual(answer["answer"], "no")
        self.assertNotIn("reading", answer)

    def test_one_coverage_change_reopens_the_other_branch(self):
        raw = (self.kit / "open-roster.json").read_bytes()
        got = json.loads(self.ask(raw, "subtract-from-y", amount=4))
        with self.assertRaisesRegex(ValueError, "decimal integer"):
            self.ask(raw, "subtract-from-y", amount=True)
        self.assertNotIn("new_reading", got)
        self.assertEqual(
            {(p["new_r"], p["x_even_answer"]) for p in got["possibilities_after_edit"]},
            {("17", "yes"), ("10", "no")},
        )
        self.assertTrue(got["source_state"]["checked_codebook_sha256"])
        self.assertIsNone(
            got["source_state"]["source_report_fields"]["source_terms"]["onward_use"]
        )
        for coverage in ("excerpt", "incomplete-decoder", None):
            packet = json.loads(raw)
            packet["coverage"] = coverage
            with self.assertRaisesRegex(ValueError, "complete decoder"):
                self.ask(json.dumps(packet).encode())
        with self.assertRaisesRegex(ValueError, "different question"):
            self.ask(raw, question="something else")
        with self.assertRaisesRegex(ValueError, "absent"):
            self.ask(raw, state="absent")

    def test_producer_withholds_readings_and_existing_vocab_translates_each_branch(
        self,
    ):
        def produce(*flags):
            return subprocess.check_output(
                [
                    *self.command,
                    "--receipt",
                    str(self.examples / "left.json"),
                    "side",
                    *flags,
                ]
            )

        data = produce("--withhold", "a", "b", "c", "d")
        view = json.loads(data)
        self.assertEqual(view["decoder"], json.loads(produce())["decoder"])
        self.assertEqual(
            view["codebook_sha256"], json.loads(produce())["codebook_sha256"]
        )
        self.assertTrue(all("reading" not in s for s in view["receipts"]))
        reply = json.loads(self.ask(data, state="b", question="side"))
        self.assertEqual(
            {(p["reading"], p["answer"]) for p in reply["possibilities"]},
            {("0", "left"), ("3", "right")},
        )
        translated = set()
        with tempfile.TemporaryDirectory() as tmp:
            packet = Path(tmp) / "one-possible-codeword.json"
            other = Path(tmp) / "destination.json"
            for option in reply["possibilities"]:
                packet.write_text(
                    json.dumps(
                        {
                            "profile": "clean-peaches.receipt/1",
                            "question": "side",
                            "codebook_sha256": reply["checked_codebook_sha256"],
                            "reading": option["reading"],
                            "label": reply["label"],
                        }
                    )
                )
                result = subprocess.check_output(
                    [
                        *self.command,
                        "--translate-receipt",
                        self.examples / "left.json",
                        self.examples / "right.json",
                        packet,
                        self.examples / "vocabulary.json",
                    ]
                )
                other.write_bytes(result)
                decoded = json.loads(
                    subprocess.check_output(
                        [
                            *self.command,
                            "--read-receipt",
                            self.examples / "right.json",
                            other,
                        ]
                    )
                )
                translated.add((option["reading"], decoded["answer"]))
        self.assertEqual(translated, {("0", "behind"), ("3", "ahead")})
        with self.assertRaisesRegex(ValueError, "available actions"):
            self.ask(data, "add-to-y", state="b", question="side", amount="1")
        for names in ([], ["a", "a"], ["absent"]):
            proc = subprocess.run(
                [
                    *self.command,
                    "--receipt",
                    self.examples / "left.json",
                    "side",
                    "--withhold",
                    *names,
                ],
                capture_output=True,
            )
            self.assertNotEqual(proc.returncode, 0)

    def test_normal_entry_uses_independent_source_question_state_and_edit(self):
        raw = (self.kit / "open.json").read_bytes()
        form = w.describe(self.command, raw)
        self.assertEqual(form["on"], w.digest(raw))
        self.assertEqual(form["current"]["states"], ["ash", "birch", "cedar"])
        with tempfile.TemporaryDirectory() as tmp:
            packet = Path(tmp) / "packet.json"
            packet.write_bytes(raw)
            dest = Path(tmp) / "reply.json"

            def run(action, *more):
                return subprocess.run(
                    [
                        sys.executable,
                        str(Path(w.__file__)),
                        str(packet),
                        "--apply",
                        "-",
                        *more,
                    ],
                    input=json.dumps(action).encode(),
                    capture_output=True,
                )

            query = {
                "question": "x-even",
                "state": "ash",
                "field": "subtract-from-y",
                "amount": 4,
                "on": form["on"],
            }
            good = run(query)
            self.assertEqual(good.returncode, 0, good.stderr)
            dest.write_bytes(good.stdout)
            self.assertEqual(run(query, "--verify", str(dest)).returncode, 0)
            for different in (
                dict(query, field="add-to-y"),
                dict(query, state="cedar"),
                dict(query, amount=3),
            ):
                self.assertNotEqual(run(different, "--verify", str(dest)).returncode, 0)
            edited = json.loads(good.stdout)
            edited["possibilities_after_edit"].pop()
            dest.write_text(json.dumps(edited))
            self.assertNotEqual(run(query, "--verify", str(dest)).returncode, 0)
            packet.write_bytes(raw + b" ")
            self.assertNotEqual(run(query).returncode, 0)


    def test_equal_integer_readings_can_still_carry_different_words(self):
        packet = {
            "question": "x-even", "states": 2, "reachable_readings": 2,
            "labels_needed": 1, "fixed_width_bits": 0,
            "decoder": [
                {"reading": "07", "answers_in_label_order": ["no"]},
                {"reading": "7", "answers_in_label_order": ["yes"]},
            ],
            "receipts": [{"state": "ash", "label": 0}, {"state": "birch", "label": 0}],
        }
        reply = json.loads(self.ask(json.dumps(packet).encode(), "subtract-from-y", amount="4"))
        self.assertEqual(reply["new_reading"], "11")
        self.assertEqual(reply["x_even_status"], "unresolved")
        self.assertNotIn("x_even_answer", reply)
        self.assertEqual(
            {(r["source_reading"], r["x_even_answer"]) for r in reply["possibilities_after_edit"]},
            {("07", "no"), ("7", "yes")},
        )


if __name__ == "__main__":
    unittest.main()
