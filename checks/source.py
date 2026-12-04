"""Check or deliberately refresh the small-core subject and its unsigned example requests."""

import argparse
import hashlib
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
CASES = {
    "row-before": ("CleanPeaches.Seed.rowCertificate", {"red": "6", "blue": "10"}),
    "row-after": ("CleanPeaches.Seed.rowCertificate", {"red": "7", "blue": "10"}),
    "bezout": ("Int.gcd_eq_gcd_ab", {"red": "6", "blue": "10"}),
    "halfway": ("CleanPeaches.Refit.bounded_iff", {}),
    "best": ("CleanPeaches.Refit.rh_of_late_best", {}),
    "six": ("CleanPeaches.SixthCut.reverse_beats_forward", {}),
    "window": ("CleanPeaches.rh_of_finite_windows", {}),
    "rh": ("CleanPeaches.riemannHypothesis", {}),
}


def subject():
    fixed = [
        "lean-toolchain",
        "lakefile.toml",
        "lake-manifest.json",
        "CleanPeaches.lean",
        "claims.json",
        "reader/Cargo.toml",
        "reader/Cargo.lock",
    ]
    files = {ROOT / f for f in fixed}
    for folder, pattern in [
        ("CleanPeaches", "*.lean"),
        ("checks", "*.lean"),
        ("reader/src", "*.rs"),
    ]:
        files.update((ROOT / folder).rglob(pattern))
    rows = [
        hashlib.sha256(p.read_bytes()).hexdigest()
        + "  "
        + p.relative_to(ROOT).as_posix()
        + "\n"
        for p in sorted(files, key=lambda p: p.relative_to(ROOT).as_posix())
    ]
    return "".join(rows).encode()


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--write", action="store_true")
    args = cli.parse_args()
    manifest = subject()
    h = "sha256:" + hashlib.sha256(manifest).hexdigest()
    products = {ROOT / "SOURCE.sha256": manifest}
    for label, (key, inputs) in CASES.items():
        packet = {
            "profile": "clean-peaches.request/1",
            "subject": h,
            "claim": key,
            "inputs": inputs,
        }
        products[ROOT / "examples" / (label + ".json")] = (
            json.dumps(packet, indent=2) + "\n"
        ).encode()
    for file, body in products.items():
        if args.write:
            file.write_bytes(body)
        elif file.read_bytes() != body:
            raise SystemExit(f"Different reviewed bytes: {file.name}")
    print(h)


if __name__ == "__main__":
    main()
