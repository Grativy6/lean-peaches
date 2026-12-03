"""Compare two voluntary CLEAN PEACHES working declarations using the Book's Floor verifier."""
import argparse
import base64
import hashlib
import json
import re
import sys
from pathlib import Path

from peaches_book.floor import strict_json_loads, verify_floor_stamp


def signed_terms(raw):
    """Verify the original bytes before interpreting the optional application profile."""
    report = verify_floor_stamp(raw)
    if report["status"] != "VALID_FLOOR_STRUCTURE_AND_SIGNATURE":
        raise ValueError("Invalid PEACHES Floor stamp: " + ", ".join(report["errors"]))
    stamp = strict_json_loads(raw)
    declaration = stamp["declaration"]
    if declaration["media_type"] != "application/json":
        raise ValueError("Working terms use application/json")
    encoded = declaration["bytes"]
    terms = strict_json_loads(base64.urlsafe_b64decode(encoded + "=" * (-len(encoded) % 4)))
    if not isinstance(terms, dict) or terms.get("profile") != "clean-peaches.working-terms/1":
        raise ValueError("Expected the CLEAN PEACHES working-terms profile")
    keys = {"profile", "artifact", "claim", "task", "decisions", "permissions"}
    if set(terms) != keys:
        raise ValueError("Working terms must supply exactly " + ", ".join(sorted(keys)))
    if not isinstance(terms["artifact"], str) or not re.fullmatch(r"sha256:[0-9a-f]{64}", terms["artifact"]):
        raise ValueError("Expected a SHA-256 artifact reference")
    for name in ("claim", "task"):
        if not isinstance(terms[name], str) or not terms[name].strip():
            raise ValueError(f"Missing {name}")
    for section in ("decisions", "permissions"):
        values = terms[section]
        if not isinstance(values, dict) or not all(
            k.strip() and isinstance(v, str) and v.strip() for k, v in values.items()
        ):
            raise ValueError(f"{section} must map names to explicit text")
    return {
        "issuer_id": report["issuer_id"],
        "stamp_id": report["stamp_id"],
        "claimed_at": stamp["claimed_at"],
        "rubric_id": stamp["rubric_id"],
        "declaration_hash": declaration["sha256"],
        "terms": terms,
    }


def compare_fields(left, right):
    result = {}
    for name in sorted(left.keys() | right.keys()):
        if name not in left:
            status = "unspecified_by_left"
        elif name not in right:
            status = "unspecified_by_right"
        elif left[name] == right[name]:
            status = "agree"
        else:
            status = "differ"
        result[name] = {"status": status, "left": left.get(name), "right": right.get(name)}
    return result


def lookup_declaration(manifest, digest, record_bytes, index_path):
    """Recover the declaration from the index whose exact bytes the subject manifest commits to."""
    record = strict_json_loads(record_bytes)
    if not isinstance(record, dict) or record.get("profile") != "clean-peaches.lookup/1":
        raise ValueError("Expected a CLEAN PEACHES lookup record")
    checkpoint = record.get("checkpoint")
    if not isinstance(checkpoint, dict) or checkpoint.get("sha256") != "sha256:" + digest:
        raise ValueError("Lookup names a different checkpoint")
    content = index_path.read_bytes()
    index_digest = hashlib.sha256(content).hexdigest()
    index_line = f"{index_digest}  reader/keystones/{index_path.name}"
    if (record.get("index") != index_path.name or record.get("index_sha256") != "sha256:" + index_digest
            or index_line not in manifest.decode("utf-8").splitlines()):
        raise ValueError("Index bytes do not match the lookup and its checkpoint")
    chapter = strict_json_loads(content)
    if not isinstance(chapter, dict) or not isinstance(chapter.get("entries"), list):
        raise ValueError("Expected an index with entries")
    entries = chapter.pop("entries")
    entry = record.get("entry")
    if not isinstance(entry, dict) or not isinstance(entry.get("key"), str):
        raise ValueError("Missing lookup entry or question key")
    matches = [e for e in entries if isinstance(e, dict) and e.get("key") == entry["key"]]
    # Compare JSON types as well as values (in Python True == 1).
    norm = lambda obj: json.dumps(obj, sort_keys=True, ensure_ascii=False)
    if norm(chapter) != norm(record.get("chapter")) or len(matches) != 1 or norm(matches[0]) != norm(entry):
        raise ValueError("Lookup entry or chapter differs from the committed index")
    claim = entry.get("declaration")
    if not isinstance(claim, str) or not claim.strip():
        raise ValueError("The committed entry has no declaration")
    return claim


def compare(artifact_digest, left_raw, right_raw, *, lookup_claim=None):
    left, right = signed_terms(left_raw), signed_terms(right_raw)
    artifact = "sha256:" + artifact_digest
    a, b = left["terms"], right["terms"]
    subject = ("artifact", "claim", "task")
    same_subject = all(a[k] == b[k] for k in subject) and a["artifact"] == artifact
    if lookup_claim is not None:
        same_subject = same_subject and a["claim"] == lookup_claim
    distinct = left["issuer_id"] != right["issuer_id"]
    if not same_subject:
        basis = "text_comparison_across_different_or_unmatched_subjects"
    elif not distinct:
        basis = "one_key_on_this_subject"
    else:
        basis = "two_keys_on_this_subject"
    result = {
        "local_artifact": artifact,
        "scope_of_comparison": basis,
        "issuers": [
            {k: record[k] for k in ("issuer_id", "stamp_id", "claimed_at", "declaration_hash")}
            for record in (left, right)
        ],
        "distinct_issuer_keys": distinct,
        "same_subject_here": same_subject,
        "subject": compare_fields({k:a[k] for k in subject}, {k:b[k] for k in subject}),
        "rubric_references": [left["rubric_id"], right["rubric_id"]],
        "decisions": compare_fields(a["decisions"], b["decisions"]),
        "permissions": compare_fields(a["permissions"], b["permissions"]),
    }

    if lookup_claim is not None:
        result["lookup"] = {"declaration": lookup_claim,
                            "left_names_it": a["claim"] == lookup_claim,
                            "right_names_it": b["claim"] == lookup_claim}
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("artifact", "left_stamp", "right_stamp"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--lookup", nargs=2, type=Path, metavar=("RECORD", "INDEX"),
                        help="Bind both claims to this reader entry in the subject manifest")
    args = parser.parse_args()
    try:
        claim = None
        if args.lookup:
            record, index = args.lookup
            manifest = args.artifact.read_bytes()
            digest = hashlib.sha256(manifest).hexdigest()
            claim = lookup_declaration(manifest, digest, record.read_bytes(), index)
        else:
            with args.artifact.open("rb") as stream:
                digest = hashlib.file_digest(stream, "sha256").hexdigest()
        result = compare(digest, args.left_stamp.read_bytes(), args.right_stamp.read_bytes(),
                         lookup_claim=claim)
    except (OSError, ValueError) as exc:
        print(str(exc), file=sys.stderr)
        return 2
    print(json.dumps(result, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
