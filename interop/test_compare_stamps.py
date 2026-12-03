"""Two independent, transient fixture keys exercise the public Floor-to-terms adapter."""
import hashlib
import json
import secrets
from pathlib import Path
import unittest

from cryptography.hazmat.primitives import serialization
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from peaches_book.floor import issuer_signature_message, prepare_floor_stamp, prepare_unsigned_stamp

from compare_stamps import compare, lookup_declaration


class WorkingTermsTest(unittest.TestCase):
    def setUp(self):
        self.artifact = b"CLEAN PEACHES test fixture"
        self.digest = hashlib.sha256(self.artifact).hexdigest()
        self.left_key = Ed25519PrivateKey.generate()
        self.right_key = Ed25519PrivateKey.generate()

    def stamp(self, key, weight="one", permissions=None, task="weigh K", rubric=None,
              claim="CleanPeaches.Quadric.ChartData.measure_allowedShifts"):
        terms = {"profile":"clean-peaches.working-terms/1",
                 "artifact":"sha256:" + hashlib.sha256(self.artifact).hexdigest(),
                 "claim":claim, "task":task,
                 "decisions":{"space":"skew", "integral-lattice-mass":weight},
                 "permissions":{"local-replay":"allow"} if permissions is None else permissions}
        pub = key.public_key().public_bytes(serialization.Encoding.Raw, serialization.PublicFormat.Raw)
        body = prepare_unsigned_stamp(public_key=pub, declaration=json.dumps(terms).encode(),
                                      media_type="application/json", claimed_at="2000-01-01T00:00:00Z",
                                      nonce=secrets.token_bytes(32), rubric_id=rubric)
        return json.dumps(prepare_floor_stamp(body, key.sign(issuer_signature_message(body)))).encode()

    def test_shared_subject_and_independent_choices(self):
        left = self.stamp(self.left_key, permissions={"local-replay":"allow", "publish-notes":"allow"})
        right = self.stamp(self.right_key, weight="two")
        r = compare(self.digest, left, right)
        self.assertTrue(r["distinct_issuer_keys"] and r["same_subject_here"])
        self.assertEqual(r["decisions"]["space"]["status"], "agree")
        self.assertEqual(r["decisions"]["integral-lattice-mass"]["status"], "differ")
        self.assertEqual(r["permissions"]["local-replay"]["status"], "agree")
        self.assertEqual(r["permissions"]["publish-notes"]["status"], "unspecified_by_right")
        self.assertEqual(compare(self.digest, right, left)["permissions"]["publish-notes"]["status"], "unspecified_by_left")

    def test_scope_key_and_artifact_are_separate_questions(self):
        a = self.stamp(self.left_key)
        self.assertFalse(compare(self.digest, a, a)["distinct_issuer_keys"])
        self.assertFalse(compare(self.digest, a, self.stamp(self.right_key, task="reprice"))["same_subject_here"])
        self.assertFalse(compare(hashlib.sha256(b"other revision").hexdigest(), a, self.stamp(self.right_key))["same_subject_here"])

    def test_rubrics_and_withholding_remain_visible(self):
        a = self.stamp(self.left_key, permissions={"share":"allow"})
        rid = "peaches:rubric:v1:" + "1" * 64
        b = self.stamp(self.right_key, permissions={"share":"withhold"}, rubric=rid)
        r = compare(self.digest, a, b)
        self.assertEqual(r["rubric_references"], [None,rid])
        self.assertEqual(r["permissions"]["share"]["status"], "differ")

    def test_two_independent_keys_can_name_the_actual_chart_declaration(self):
        root = Path(__file__).resolve().parents[1]
        index = root / "reader/keystones/regular-chart.json"
        self.artifact = (root / "checkpoints/fixed-quadric.sources.sha256").read_bytes()
        digest = hashlib.sha256(self.artifact).hexdigest()
        chapter = json.loads(index.read_bytes())
        entry = next(e for e in chapter.pop("entries") if e["key"] == "chart.label")
        record = {"profile": "clean-peaches.lookup/1", "chapter": chapter, "entry": entry,
                  "index": index.name, "index_sha256": "sha256:" + hashlib.sha256(index.read_bytes()).hexdigest(),
                  "checkpoint": {"sha256": "sha256:" + digest}}
        def check():
            return lookup_declaration(self.artifact, digest, json.dumps(record).encode(), index)
        claim = check()
        left = self.stamp(self.left_key, claim=claim, permissions={"local-replay":"allow", "publish-notes":"allow"})
        right = self.stamp(self.right_key, claim=claim)
        result = compare(digest, left, right, lookup_claim=claim)
        self.assertEqual(result["scope_of_comparison"], "two_keys_on_this_subject")
        self.assertEqual(result["permissions"]["publish-notes"]["status"], "unspecified_by_right")
        # Matching signatures on a different claim do not adopt this particular question.
        a, b = self.stamp(self.left_key), self.stamp(self.right_key)
        self.assertFalse(compare(digest, a, b, lookup_claim=claim)["same_subject_here"])
        entry["answer"] += " Changed after lookup."
        with self.assertRaisesRegex(ValueError, "differs"):
            check()

    def test_altered_stamp_is_not_interpreted(self):
        a = self.stamp(self.left_key)
        b = json.loads(self.stamp(self.right_key))
        b["claimed_at"] = "2000-01-02T00:00:00Z"
        with self.assertRaisesRegex(ValueError,"Invalid PEACHES Floor stamp"):
            compare(self.digest, a, json.dumps(b).encode())


if __name__ == "__main__":
    unittest.main()
