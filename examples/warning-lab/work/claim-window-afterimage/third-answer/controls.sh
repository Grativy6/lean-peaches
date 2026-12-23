#!/usr/bin/env bash
set -euo pipefail
: "${TESTDIR:?Supply a new folder and compiled modules on LEAN_PATH}"
cd "$TESTDIR"
set -C
cat > Valid.lean <<'LEAN'
import TriangleAudit
open Window.Spill
example : seen 11 9=240 := by rw [rows11];decide
example : seen 11 10=240 := by rw [rows11];decide
example : seen 11 11=368 := by rw [rows11];decide
example : seen 11 8000=2160 := tail11 _ (by decide)
example : seen 14 10=seen 14 11 := by rw [rows14,rows14];decide
example : seen 46 9=seen 46 11 := by rw [rows46,rows46];decide
example : sufficient 3 := (exact_width _).mpr le_rfl
example : ¬sufficient 2 := by rw [exact_width];decide
example : sufficient (2^2) := (two_bits _).mpr le_rfl
example : ∃ f, adequate 11 f := each_limit 11 (by unfold seven;decide)
LEAN
lean -j1 -s65536 -DwarningAsError=true Valid.lean
echo 'PASS 10 examples'
for x in Shared Same Last;do
  head -2 Valid.lean > "$x.lean"
done
echo 'example : sufficient 2 := by rw [exact_width];decide' >>Shared.lean
echo 'example : seen 11 10=seen 11 11 := by rw [rows11,rows11];decide' >>Same.lean
echo 'example : seen 11 500=368 := by rw [tail11 _ (by decide)];decide' >>Last.lean
for x in Shared Same Last;do
  if lean -j1 -s65536 -DwarningAsError=true "$x.lean" >"$x.log" 2>&1;then exit 1;fi
  grep -q 'decide.*proved that the proposition' "$x.log"
  echo "Rejected $x"
  head -c 168 "$x.log";echo
done
