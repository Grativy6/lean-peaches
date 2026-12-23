#!/usr/bin/env bash
set -euo pipefail
: "${TESTDIR:?use a fresh directory with the compiled proof modules on LEAN_PATH}"
cd "$TESTDIR"
set -C
cat > Good.lean <<'LEAN'
import SplitTotals
open Window.Growing Window.Meters Window.Warning
set_option exponentiation.threshold 5400
example : (Always 24 three 1 1 24) := (three_rate (by decide) (by decide) (by decide)).mpr (by decide)
example : (¬Always 24 three 1 1 23) := mt (three_rate (by decide) (by decide) (by decide)).mp (by decide)
example : ¬Always 24 four 1 1 24 := period_examples.1
example : Always 24 four 4 1 24 := period_examples.2.1
example : Always 24 four 7 1 24 := period_examples.2.2.1
example : Covers 24 three 4199 130 := (boundaryA 130).mpr le_rfl
example : Covers 24 three 4200 128 := (boundaryB 128).mpr le_rfl
example : Covers 24 four 4200 124 := (boundaryC 124).mpr le_rfl
example : ¬Covers 24 four 4199 0 := crosses.2.1
example : ¬Attainable 24 29 4199 := mt (attainable29 _).mp (by decide)
example : Attainable 24 29 4200 := (attainable29 _).mpr (by decide)
example : ¬Extra nextRow 24 := new_match.2.2.2.2.2.2
example : ¬Extra row24 24 := full_match.2.2.2.2.2.2
example : canRead 2 5 1=false := by decide +kernel
example : canRead 2 5 2=true := by decide +kernel
example : Covers 1 1 17 16 := (one_budget (by decide)).mpr (by decide)
example : ¬Covers 1 1 17 17 := mt (one_budget (by decide)).mp (by decide)
example : stepSize 1 217 6=13888 := one_step_control.1
example : charge 24 four=64 := four_price
example : charge 24 three=59 := three_price
example : ¬passPlan 7 (.leaf [0]) (.leaf [1]) []=true := by decide +kernel
example : pack [-(base:ℤ),1]=0 ∧ base≤mass [-(base:ℤ),1] := by decide +kernel
LEAN
lean -j1 -DwarningAsError=true Good.lean
echo "PASS 22 controls"
for n in A B C Wrong One Split Neighbor Changed Carry TooFast;do
  printf 'import SplitTotals\nopen Window.Growing Window.Meters Window.Warning\nset_option exponentiation.threshold 5400\n' > "$n.lean"
done
echo 'example : Covers 24 three 4199 131 := by rw [boundaryA];decide' >> A.lean
echo 'example : Covers 24 three 4200 129 := by rw [boundaryB];decide' >> B.lean
echo 'example : Covers 24 four 4200 125 := by rw [boundaryC];decide' >> C.lean
echo 'example : Attainable 24 29 4199 := by rw [attainable29];decide' >> Wrong.lean
echo 'example : Covers 1 1 17 17 := by rw [one_budget (by decide)];decide' >> One.lean
echo 'example : (∃ n, Echo 24 (2^92*four) (125-92) n 4200) := by rw [everyC 92 (by decide)];decide' >> Split.lean
echo 'example : ¬(∃ n, Echo 24 (2^93*four) (125-93) n 4200) := by rw [everyC 93 (by decide)];decide' >> Neighbor.lean
echo 'example : passPlan 7 (.leaf [0]) (.leaf [1]) []=true := by decide +kernel' >> Changed.lean
echo 'example : passPlan 7 (.leaf [-(base:ℤ),1]) (.leaf []) []=true := by decide +kernel' >> Carry.lean
echo 'example : Always 24 four 4 1 23 := by rw [exact_four_rate (by decide) (by decide)];decide' >> TooFast.lean
for n in A B C Wrong One Split Neighbor Changed Carry TooFast;do
  if lean -j1 -DwarningAsError=true "$n.lean" > "$n.log" 2>&1;then echo "Unexpected acceptance $n";exit 1;fi
  grep -q 'decide.*proved that the proposition' "$n.log" || { head -c 550 "$n.log";exit 1; }
  echo "Rejected $n";head -c 190 "$n.log";echo
done
