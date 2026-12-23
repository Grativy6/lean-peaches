#!/bin/sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out"
lean --version
lean -s65536 -j2 -DwarningAsError=true -o "$out/WhoGoesFirst.olean" WhoGoesFirst.lean
lean -s65536 -j2 -DwarningAsError=true --run Audit.lean
python3 -B controls.py
