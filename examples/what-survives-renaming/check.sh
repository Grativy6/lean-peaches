#!/usr/bin/env bash
# Invoke with bash in a Lean environment containing the two upstream modules.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
mkdir "$work/OneEdge"
base="$src/../every-sufficient-bit/OneEdge"
cp "$base"/*.lean "$src"/OneEdge/*.lean "$work/OneEdge/"
cp "$src/Audit.lean" "$work/"
# Some Lake installations give relative entries. Resolve them before cd.
IFS=: read -r -a paths <<< "${LEAN_PATH:-}"
export LEAN_PATH="$work"
for path in "${paths[@]}"; do
  case "$path" in
    /*) LEAN_PATH+=":$path" ;;
    ?*) LEAN_PATH+=":$PWD/$path" ;;
  esac
done
cd "$work"
lean --version
for name in Graph Geometry Counts Domination Matching Neighborhood Closed Induced Result Flips Bridge Rows Spine Observers Broadcast Branches Hidden Cost Colors AllBits Fixed Seven Relabel CutTools Carry Small Shape Separate Tail Valence Switches ClosedTail Heavy Eight Threshold; do
  echo "Checking OneEdge.$name"
  lean -DwarningAsError=true -o "OneEdge/$name.olean" "OneEdge/$name.lean"
done
lean -DwarningAsError=true Audit.lean
echo 'Guarded axiom checks passed. Replaying the proof modules.'
LEAN_NUM_THREADS=2 leanchecker -v OneEdge
