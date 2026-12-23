#!/bin/sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out"
lean --version
lean --root=../before-one -s65536 -j2 -DwarningAsError=true -o "$out/BeforeOne.olean" ../before-one/BeforeOne.lean
for mod in EarnTwo TheQuietRoom TwoVoices; do
  lean -s65536 -j2 -DwarningAsError=true -o "$out/$mod.olean" "$mod.lean"
done
lean -s65536 -j2 -DwarningAsError=true --run Audit.lean

python3 -B controls.py
