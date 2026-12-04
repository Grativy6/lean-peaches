"""Black-box checks using independent inputs and the actual Lean and Rust entry points."""

import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
EXE = Path(sys.argv[1]).resolve()


def call(mode, raw, *flags, success=True):
    p = subprocess.run(
        [EXE, mode, "-", "--root", ROOT, "--json", *flags],
        input=raw,
        capture_output=True,
    )
    if success:
        assert p.returncode == 0, p.stderr.decode()
        return json.loads(p.stdout)
    assert p.returncode != 0, (p.stdout, p.stderr)
    return p.stderr.decode()


def sample(name):
    return (ROOT / "examples" / (name + ".json")).read_bytes()


def edit(data, x, y):
    obj = json.loads(data)
    obj["inputs"] = {"red": str(x), "blue": str(y)}
    return json.dumps(obj, separators=(",", ":")).encode()


def fingerprint(report):
    parts = [
        "clean-peaches.result/1",
        report["subject"],
        report["claim"],
        report["request_sha256"],
        report["math"],
    ]
    body = json.dumps(
        parts, ensure_ascii=False, sort_keys=True, separators=(",", ":")
    ).encode()
    return "sha256:" + hashlib.sha256(body).hexdigest()


def main():
    before, after = sample("row-before"), sample("row-after")
    assert call("inspect", before)["math"]["status"] == "inspected"
    assert call("replay", sample("rh"))["math"] == {"status": "open"}
    original = call("replay", before)
    changed = call("replay", after)
    assert dict(original["math"]["fields"]) == {
        "reading": "2",
        "returns": "yes",
        "test scale": "1/2",
        "scaled red": "6/2",
        "scaled blue": "10/2",
    }
    assert dict(changed["math"]["fields"]) == {
        "reading": "4",
        "returns": "no",
        "test scale": "1/4",
        "scaled red": "7/4",
        "scaled blue": "10/4",
    }
    assert changed["observation"]["result_sha256"] == fingerprint(changed)
    for x, y, c, passes, probe in [
        (4, 8, 0, "no", "1/8"),
        (0, 0, 0, "yes", "1/1"),
        (-6, -10, -2, "yes", "1/-2"),
    ]:
        row = dict(call("replay", edit(after, x, y))["math"]["fields"])
        assert (row["reading"], row["returns"], row["test scale"]) == (
            str(c),
            passes,
            probe,
        )
    width = 10**65
    big = dict(call("replay", edit(after, width + 1, 2 * width))["math"]["fields"])
    assert big["reading"] == "2" and big["returns"] == "no"
    for x, y in [(6, 10), (-6, 10), (0, 0)]:
        from math import gcd

        v = dict(call("replay", edit(sample("bezout"), x, y))["math"]["fields"])
        assert (
            int(v["gcd"])
            == gcd(x, y)
            == x * int(v["red coefficient"]) + y * int(v["blue coefficient"])
        )
    with TemporaryDirectory(prefix="peaches-received-") as td:
        received = Path(td) / "result.json"
        received.write_text(json.dumps(changed))
        assert call("replay", after, "--expect", received)["compared_math_report"]
        assert "different" in call(
            "replay", before, "--expect", received, success=False
        )
        bad = json.loads(received.read_bytes())
        bad["inputs"]["red"] = "99"
        received.write_text(json.dumps(bad))
        assert "different" in call("replay", after, "--expect", received, success=False)
        bad = json.loads(json.dumps(changed))
        bad["math"]["fields"][0][1] = "5"
        bad["observation"]["result_sha256"] = fingerprint(bad)
        received.write_text(json.dumps(bad))
        err = call("replay", after, "--expect", received, success=False)
        assert "Lean did not accept" in err and "false" in err, err
    for name, status in [
        ("halfway", "checked_implication"),
        ("best", "checked_implication"),
        ("six", "checked_theorem"),
        ("window", "checked_implication"),
    ]:
        report = call("replay", sample(name))
        assert report["math"]["status"] == status
        assert set(report["math"]["axioms"]) <= {
            "propext",
            "Classical.choice",
            "Quot.sound",
        }
    assert "Repeated JSON field" in call(
        "inspect", before.replace(b'"red":', b'"red":"99","red":'), success=False
    )
    wrong = json.loads(after)
    wrong["subject"] = "sha256:" + "0" * 64
    assert "digest differs" in call(
        "inspect", json.dumps(wrong).encode(), success=False
    )
    print(
        "Rows, arbitrary-size integer, Bézout, changed scope, kernel rejection, refits and open RH all passed."
    )


if __name__ == "__main__":
    main()
