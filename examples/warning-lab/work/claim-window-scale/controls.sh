#!/usr/bin/env bash
set -euo pipefail
: "${TESTDIR:?fresh folder and compiled Boundary on LEAN_PATH}"
cd "$TESTDIR"
set -C
cat > Controls.lean <<'LEAN'
import Boundary
open Window.Scale Window.EvenRoot
example : ∃ f, Fits 9 128 f := (any_fit_iff 9 128 (by decide)).mpr (by decide +kernel)
example : ¬∃ f, Fits 9 64 f := mt (any_fit_iff 9 64 (by decide)).mp (by decide +kernel)
example : Clears 10 1 := even_case (by decide)
example : Clears 0 1 := even_case (by decide)
example : Clears 9 384 := (clears_iff 9 384).mpr (by decide +kernel)
example (n : ℕ) : ¬At 9 127 (Window.Turn.shift 18 n) :=
  mt (exact_for_eighteen 127 n).1.mp (by decide)
example : credit 9=11 := credit_exact row18
example : credit 10=27 := credit_exact row20
example : credit 8=30 := credit_exact row16
example : Test 10 27=true := (test_iff _ _).mpr row20
example : Test 10 21=false := by decide +kernel
example : Window.Warning.Extra 90 2 := (Window.Warning.two_iff _).mpr (.inr rfl)
example : Window.Warning.Extra 23 3 := (Window.Warning.three_iff _).mpr (.inr rfl)
example : Room 9 33554432 3728263 := room18
example : Room 10 33554432 3355438 := room20
example : ¬Room 10 33554432 3355439 := limits_of_test.2
example : (2:ℤ)∣row 9 5 := (fixed_divisor _ _).mp (by rw [common_table.2.1];decide) 5
example : ¬(2:ℤ)^28 ∣ row 10 32 := (exact_grid row20 32).2
LEAN
lean -j1 -DwarningAsError=true Controls.lean
echo "PASS 18 checks"
for n in Small Even Point Pole More Wrong Row Cost; do
  printf 'import Boundary\nopen Window.Scale Window.EvenRoot\n' > "$n.lean"
done
echo 'example : ∃ f, Fits 9 64 f := by rw [any_fit_iff _ _ (by decide),show needed 9=128 by decide +kernel];decide' >> Small.lean
echo 'example : ¬Clears 10 1 := by rw [clears_iff,show needed 10=1 by decide +kernel];decide' >> Even.lean
echo 'example : At 9 127 (Window.Turn.shift 18 37) := by rw [(exact_for_eighteen _ _).1];decide' >> Point.lean
echo 'example : Test 10 28=true := by decide +kernel' >> Pole.lean
echo 'example : credit 10=28 := by rw [credit_exact row20];decide' >> More.lean
echo 'example : credit 9=10 := by rw [credit_exact row18];decide' >> Wrong.lean
echo 'example : common 9=8192 := by rw [common_table.2.1];decide' >> Row.lean
echo 'example : Price 10 76 := by unfold Price;decide +kernel' >> Cost.lean
for n in Small Even Point Pole More Wrong Row Cost; do
  if lean -j1 -DwarningAsError=true "$n.lean" > "$n.log" 2>&1;then echo "Unexpected pass $n";exit 1;fi
  grep -q 'decide.*proved that the proposition' "$n.log" || { head -c 460 "$n.log";exit 1; }
  echo "Rejected $n"
  head -c 140 "$n.log";echo
done
