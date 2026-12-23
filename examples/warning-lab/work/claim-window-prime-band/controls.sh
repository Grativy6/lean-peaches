#!/usr/bin/env bash
set -euo pipefail
: "${TESTDIR:?fresh directory with the compiled modules on LEAN_PATH}"
cd "$TESTDIR"
set -C
cat > Good.lean <<'LEAN'
import LedgerBridge
open LastStep Window.PrimeBand Window.Warning Window.Growing EarnedShelf.Learning TinyNo.Evidence
example : LastStep.Plan 15 [8] := endpoints.1
example : ¬LastStep.Plan 16 [8] := endpoints.2
example : (∃ xs : List ℕ, xs.length≤9 ∧ LastStep.Plan 16 xs) := (fixed_price (by decide : 7≤16) _).mpr (by decide)
example : ¬(∃ xs : List ℕ, xs.length≤8 ∧ LastStep.Plan 16 xs) := mt (fixed_price (by decide : 7≤16) _).mp (by decide)
example : gremlin 52=true := (gremlin_iff 52).mpr (by decide)
example : gremlin 43=false := by decide +kernel
example : Same (17^2) 52 43 := by decide +kernel
example : ¬Same (17^3) 52 43 := by decide +kernel
example : Same (17^3) 919 1488 := by decide +kernel
example : ¬Same (19^2) 52 43 := by rw [exact19];decide
example : ¬Attainable 16 19 17 := mt (rule19 _).mp (by decide)
example : Attainable 6 11 9 := (five_steps (k:=6) (by norm_num) (by decide) 9).mpr (Or.inr (Or.inr ⟨Or.inl rfl,rfl⟩))
example : Attainable 8 13 9 := (five_steps (k:=8) (by norm_num) (by decide) 9).mpr (Or.inr (Or.inr ⟨Or.inr rfl,rfl⟩))
example : ¬Attainable 24 29 4199 := mt (new_29 _).mp (by decide)
example : ¬Open (record 4) := nodoor
example : ¬Settled digit (record 2) := still_two.start
example : Knows (record 3) (fun n => digit n=9) := resolved_at_three.2
example : ¬Knows (record 4) (fun _ => True) := no_vacuous _
example : ¬Minimal (record 2) fullUpdate digit := spent_more.2
example : Minimal (record 2) rejectOne digit := earned_no.1
example : ¬Settled TinyNo.Choice.supportsA (After TinyNo.Choice.prior TinyNo.Choice.dropOne) := (pause 17).2.2.1
example : Extra 33 16 := early_control.1
LEAN
lean -j1 -DwarningAsError=true Good.lean
echo "PASS 22 controls"
for n in Short Overlap Overcount Stay Remove Boundary Pair Forget Force;do
  printf 'import LedgerBridge\nopen LastStep Window.PrimeBand Window.Warning Window.Growing EarnedShelf.Learning TinyNo.Evidence\n' > "$n.lean"
done
echo 'example : (∃ xs : List ℕ, xs.length≤8 ∧ LastStep.Plan 16 xs) := by rw [fixed_price (by decide)]; decide' >> Short.lean
echo 'example : gremlin 43=true := by rw [gremlin_iff];decide' >> Overlap.lean
echo 'example : Attainable 16 19 17 := by rw [rule19];decide' >> Overcount.lean
echo 'example : record 3 332 := by rw [stage3];decide' >> Stay.lean
echo 'example : record 2 1 := by rw [stage2];decide' >> Remove.lean
echo 'example : Attainable 24 29 25 := by rw [new_29];decide' >> Boundary.lean
echo 'example : Same (19^2) 1 9 := by rw [exact19];decide' >> Pair.lean
echo 'example : ¬record 2 341 := by rw [stage2];decide' >> Forget.lean
echo 'example : Full 17 := by rw [←through_iff];decide +kernel' >> Force.lean
for n in Short Overlap Overcount Stay Remove Boundary Pair Forget Force;do
  if lean -j1 -DwarningAsError=true "$n.lean" > "$n.log" 2>&1;then echo "Unexpected acceptance $n";exit 1;fi
  grep -q 'decide.*proved that the proposition' "$n.log" || { head -c 445 "$n.log";exit 1; }
  echo "Rejected $n";head -c 155 "$n.log";echo
done
