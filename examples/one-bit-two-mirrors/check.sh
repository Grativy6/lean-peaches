#!/bin/sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cp ./*.lean ./check.py ./lean-toolchain "$out/"
lean --version
python3 -B inspect_entry.py
python3 -B regenerate.py
lean -t0 OneBitTwoMirrors.lean > "$out/core.txt"
diff -u standalone-log.txt "$out/core.txt"
cat "$out/core.txt"
if [ "${1:-}" = --quick ]; then exit 0; fi
python3 -B "$out/check.py" > "$out/build.txt" || { cat "$out/build.txt"; exit 1; }
cat "$out/build.txt"
grep 'depends on axioms' "$out/build.txt" > "$out/audit.txt"
diff -u axioms.txt "$out/audit.txt"
