#!/bin/sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out"
lean --version
# Reuse the original Workshop 38 definitions and results.
(cd ../closing-time && lean -DwarningAsError=true -o "$out/ClosingTime.olean" ClosingTime.lean)
for mod in EveryBook EveryLower FiveMarks NoLimit; do
  lean -DwarningAsError=true -o "$out/$mod.olean" "$mod.lean"
done
lean -DwarningAsError=true --run Audit.lean
python3 -B controls.py
