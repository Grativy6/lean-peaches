"""Optional end-to-end test with three disposable Floor issuer keys. Only public envelopes leave memory."""

import argparse
import hashlib
import json
from pathlib import Path
import secrets
import subprocess
from tempfile import TemporaryDirectory

from cryptography.hazmat.primitives import serialization
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from peaches_book.floor import (
    derive_issuer_id,
    issuer_signature_message,
    prepare_floor_stamp,
    prepare_unsigned_stamp,
)

ROOT = Path(__file__).resolve().parents[1]
PACKET = ROOT / "examples/row-after.json"


def compact(obj):
    return json.dumps(obj, ensure_ascii=False, separators=(",", ":")).encode()


def pub(key):
    return key.public_key().public_bytes(
        serialization.Encoding.Raw, serialization.PublicFormat.Raw
    )


def stamp(key, body):
    unsigned = prepare_unsigned_stamp(
        public_key=pub(key),
        declaration=body,
        media_type="application/json",
        claimed_at="2000-01-01T00:00:00Z",
        nonce=secrets.token_bytes(32),
        rubric_id=None,
    )
    return (
        compact(
            prepare_floor_stamp(unsigned, key.sign(issuer_signature_message(unsigned)))
        )
        + b"\n"
    )


def exercise(exe, folder):
    original = PACKET.read_bytes()
    granting, agent, observer = (Ed25519PrivateKey.generate() for _ in range(3))
    terms = {
        "profile": "clean-peaches.grant/1",
        "agent": derive_issuer_id(pub(agent)),
        "request_sha256": "sha256:" + hashlib.sha256(original).hexdigest(),
        "uses": ["replay"],
    }
    g = folder / "grant.floor.json"
    a = folder / "agent.floor.json"
    observed = folder / "observer.floor.json"
    g.write_bytes(stamp(granting, compact(terms)))
    a.write_bytes(stamp(agent, original))

    def run(mode, *flags, packet=PACKET):
        return json.loads(
            subprocess.check_output(
                [exe, mode, packet, "--json", "--root", ROOT, *flags]
            )
        )

    no = run("replay")
    yes = run("replay", "--grant", g, "--agent", a)
    assert (
        no["math"] == yes["math"]
        and no["observation"]["result_sha256"] == yes["observation"]["result_sha256"]
    )
    assert no["authority"]["replay"] == "no_public_grant_shown"
    assert yes["authority"]["replay"] == "within_presented_scope"
    assert yes["authority"]["publish_notes"] == "outside_presented_scope"
    assert (
        yes["authority"]["grant"]["issuer_key"]
        != yes["authority"]["agent"]["issuer_key"]
    )
    observed.write_bytes(stamp(observer, compact(yes["observation"])))
    again = run("replay", "--observed", observed)
    prior = again["presented_observation"]
    assert (
        prior["status"] == "mathematics_reproduced"
        and not prior["same_presented_evidence"]
    )
    assert again["authority"]["replay"] == "no_public_grant_shown"
    assert (
        run("inspect", "--grant", g)["authority"]["replay"] == "agent_link_unresolved"
    )
    assert (
        run("inspect", "--grant-ref", "private:local-review")["authority"]["replay"]
        == "referenced_unavailable"
    )
    assert (
        run(
            "inspect",
            "--grant",
            g,
            "--agent",
            a,
            packet=ROOT / "examples/row-before.json",
        )["authority"]["replay"]
        == "outside_presented_scope"
    )
    with TemporaryDirectory(prefix="peaches-scope-test-") as tmp:
        wrong = Path(tmp) / "wrong.floor.json"
        wrong.write_bytes(stamp(Ed25519PrivateKey.generate(), original))
        assert (
            run("inspect", "--grant", g, "--agent", wrong)["authority"]["replay"]
            == "different_agent"
        )
        bad = json.loads(g.read_bytes())
        body = bad["declaration"]["bytes"]
        bad["declaration"]["bytes"] = ("A" if body[0] != "A" else "B") + body[1:]
        wrong.write_bytes(compact(bad))
        invalid = run("inspect", "--grant", wrong, "--agent", a)["authority"]
        assert (
            invalid["grant"]["status"] == "invalid_stamp"
            and invalid["replay"] == "grant_unverified"
        )
        assert (
            run("inspect", "--observed", observed)["presented_observation"]["status"]
            == "signed_observation_only"
        )
        assert (
            run(
                "inspect",
                "--observed",
                observed,
                packet=ROOT / "examples/row-before.json",
            )["presented_observation"]["status"]
            == "different_request_or_subject"
        )
    print(
        "Same checked mathematics with a grant and a gap. Agent, scope, altered stamp and independent observation controls passed."
    )


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("reader", type=Path)
    cli.add_argument(
        "--save-examples",
        type=Path,
        help="new empty directory for the three public test stamps",
    )
    opts = cli.parse_args()
    if opts.save_examples:
        opts.save_examples.mkdir(exist_ok=False)
        exercise(opts.reader.resolve(), opts.save_examples)
    else:
        with TemporaryDirectory(prefix="peaches-book-demo-") as d:
            exercise(opts.reader.resolve(), Path(d))
