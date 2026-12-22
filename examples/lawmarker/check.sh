#!/bin/sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out"
lean --version
lean -DwarningAsError=true -o "$out/Lawmarker.olean" Lawmarker.lean
lean -DwarningAsError=true --run Audit.lean
python3 -B controls.py
