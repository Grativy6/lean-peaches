#!/bin/sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out"
lean --version
lean -DwarningAsError=true -o "$out/CherryPicker.olean" CherryPicker.lean
lean -DwarningAsError=true --run Audit.lean
lean -DwarningAsError=true Demo.lean
