"""Locate or compare a local copy of an upstream chapter. Uses no network."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys


def digest(path):
    h = sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def main():
    root = Path(__file__).resolve().parent
    chapters = {p.parent.name: p for p in root.glob("*/source.json")}
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("chapter", choices=sorted(chapters))
    parser.add_argument("files", nargs="*", type=Path, help="One or more unmodified source files")
    args = parser.parse_args()
    pin = json.loads(chapters[args.chapter].read_text(encoding="utf8"))
    base = f"{pin['repository']}/blob/{pin['commit']}/{pin['directory']}"
    print(pin["title"], pin["edition"])
    print(base)
    if not args.files:
        print("Source pointers only. No local file was compared.")
        for item in pin["tex_routes"]:
            lo, hi = item["lines"]
            print(f"  {lo}-{hi}  {item['role']}")
        return 0
    status = 0
    for file in args.files:
        try:
            if not file.is_file():
                print("Unavailable", file, file=sys.stderr)
                status = 1
                continue
            h = digest(file)
        except OSError as err:
            print("Cannot read", file, err, file=sys.stderr)
            status = 1
            continue
        matches = [name for name, data in pin["files"].items() if data["sha256"] == h]
        if not matches:
            print("Different bytes", file, h, file=sys.stderr)
            status = 1
        else:
            print("Matched", matches[0], h, file)
    print("Only the named files were compared. A byte match does not verify the mathematics.")
    return status


if __name__ == "__main__":
    sys.exit(main())
