"""Pack a line of named alternatives, or check one withdrawal against a label."""
import argparse
import hashlib
import json
from pathlib import Path
import sys

from codec import Codebook, witness, validate, check_interval

PROFILE = "lean-peaches.intervals/1"


def digest(fields):
    canonical = json.dumps(fields, sort_keys=True, separators=(",", ":")).encode()
    return "sha256:" + hashlib.sha256(canonical).hexdigest()


def distinct(pairs):
    values = {}
    for k, v in pairs:
        if k in values:
            raise ValueError(f"Repeated field {k!r}")
        values[k] = v
    return values


def load(file):
    raw = sys.stdin.buffer.read() if file == "-" else Path(file).read_bytes()
    return json.loads(raw.decode("utf-8-sig"), object_pairs_hook=distinct)


def packet(book, turns, scope=None):
    if scope is not None and (not isinstance(scope, str) or not scope.strip()):
        raise ValueError("A supplied scope must be a nonempty name")
    fields = {"profile": PROFILE, "links": book.n, "scope": scope,
              "label": book.pack(turns).hex()}
    return {**fields, "digest": digest(fields)}


def reopen(book, data, expected=None):
    if not isinstance(data, dict) or set(data) != {"profile", "links", "label", "digest", "scope"}:
        raise ValueError("Expected one interval packet")
    if data["profile"] != PROFILE or type(data["links"]) is not int or data["links"] != book.n:
        raise ValueError("The profile or link count differs")
    if data["scope"] is not None and (not isinstance(data["scope"], str) or not data["scope"].strip()):
        raise ValueError("Invalid scope name")
    if data["digest"] != digest({k:v for k,v in data.items() if k != "digest"}):
        raise ValueError("Packet digest mismatch")
    if expected is not None and data["digest"] != expected:
        raise ValueError("This is a different packet from the selected one")
    text = data["label"]
    if not isinstance(text, str) or len(text) != book.width*2 or any(c not in "0123456789abcdef" for c in text):
        raise ValueError("Expected a lowercase hex label of the agreed length")
    return book.unpack(bytes.fromhex(text))


def merge(book, packets):
    """Unite two or more lists under one declared naming scheme."""
    if len(packets) < 2:
        raise ValueError("Choose at least two packets")
    rows = set()
    for data in packets:
        rows.update(reopen(book, data))
        if data["scope"] != packets[0]["scope"]:
            raise ValueError("The selected scopes differ")
    return packet(book, rows, packets[0]["scope"])


def question(book, data, lost, drops, expected=None):
    ignored = {check_interval(book.n, pair) for pair in drops}
    if len(ignored) > 1:
        raise ValueError("Two named withdrawals need the source log. This packet covers at most one.")
    row = reopen(book, data, expected)
    turn = next(iter(ignored), None)
    lost = sorted(set(lost))
    result = witness(book.n, row, lost, turn)
    if result is None:
        text = "No recorded interval survives these withdrawals."
    else:
        text = f"Interval [{result[0]}, {result[1]}] survives. All of its links remain."
    unavailable = f"Unavailable links {lost}." if lost else "All links are available."
    excepted = f"The record for {list(turn)} is ignored." if turn else "No route is ignored."
    return {
        "chapter": "When a record is withdrawn", "revision": 1,
        "origin": "Lean PEACHES interval client",
        "entries": [{
            "key": "interval.survives",
            "question": "Does any recorded interval still cover only available links?",
            "given": (f"A nonempty log on links 1 through {book.n}, with at most one record per "
                      f"interval. {unavailable} {excepted}"),
            "answer": text,
            "limit": ("This compares a selected packet with one withdrawal scenario. Each lookup "
                      "starts from the original log. More than one ignored interval may require "
                      "source records the label cannot recover."),
            "source": "CleanPeaches/Translation/Withdrawals.lean",
            "declaration": "CleanPeaches.Withdrawals.enough",
            "also": ["CleanPeaches.Withdrawals.exact_list","CleanPeaches.Withdrawals.bit_price"],
            "tags": ["withdrawal","interval","survival","one","retained"],
            "input": {"profile": PROFILE, "packet_digest": data["digest"], "links": book.n,
                      "scope": data["scope"],
                      "unavailable": lost, "ignored": turn},
            "result": {"survives": result is not None, "witness": result},
            "basis": "integer label decoded locally"
        }]
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest="mode", required=True)
    for mode in ("count", "pack", "merge", "ask"):
        sub = modes.add_parser(mode)
        sub.add_argument("links",type=int,help="Agreed line length")
        if mode == "pack":
            sub.add_argument("--scope", help="Optional shared link and interval vocabulary")
        if mode == "merge":
            sub.add_argument("files", nargs="+", help="Packets referring to the same line")
        elif mode != "count":
            sub.add_argument("file",help="UTF-8 JSON input, or - for stdin")
        if mode == "ask":
            sub.add_argument("--without",nargs="+",type=int,action="extend",default=[],metavar="LINK")
            sub.add_argument("--ignore",nargs=2,type=int,action="append",default=[],metavar=("LEFT","RIGHT"))
            sub.add_argument("--expect",metavar="DIGEST",help="Check against a separately retained packet digest")
            sub.add_argument("--chapter",action="store_true",help="Write a Lean PEACHES question index")
    args = parser.parse_args()
    try:
        if args.mode == "count":
            book = Codebook(args.links)
            print(f"{book.count} labels, {book.bits} bits, {book.width} whole bytes per raw label.")
            return
        if args.mode == "merge":
            out = merge(Codebook(args.links), [load(f) for f in args.files])
            print(json.dumps(out, separators=(",", ":")))
            return
        data = load(args.file)
        if args.mode == "pack":
            if not isinstance(data, list):
                raise ValueError("Expected a list of intervals")
            validate(args.links, data)
            out = packet(Codebook(args.links), data, args.scope)
        else:
            out = question(Codebook(args.links),data,args.without,args.ignore,args.expect)
            if not args.chapter:
                entry = out["entries"][0]
                print(entry["given"])
                print(entry["answer"])
                print(entry["limit"])
                return
        print(json.dumps(out, separators=(",", ":")))
    except (OSError, ValueError, RecursionError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
