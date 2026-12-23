#!/usr/bin/env bash
set -euo pipefail
: "${TESTDIR:?fresh directory with the compiled modules on LEAN_PATH}"
cd "$TESTDIR"
set -C
cat > Good.lean <<'LEAN'
import ParityLaw
open Window.Block Window.K Window.Warning
example : FitsSlope 1 1 2 := three_slope _ _
example : ¬FitsSlope 2 1 2 := by rw [equal_parity (by decide)];decide
example : FitsSlope 17 23 65 := by rw [equal_parity (by decide)];decide
example : ¬FitsSlope 42 16 17 := by rw [equal_parity (by decide)];decide
example : Extra 23 3 := exception_is_real.1
example : ¬24∣Nat.lcmUpto 3*2 := exception_is_real.2
example : Extra 11 5 := first_sharp.1
example : ¬11<(2:ℕ)^(2*5-7) := first_sharp.2.2
example : Extra 31 15 := halfway 15
example : Extra 63 31 := halfway 31
example : stepCount 3=11 := gap15.1
example : stepCount 4=17 := gap31.1
example : Follows 3 65 := real65
example : position 3 65=1039 := short_17.1
example : (ways (position 3 65) (limit 3)).trailingZeros=17 := short_17.2
example : ¬Candidate 3 65 := fun h => gone15 h (by decide)
example : bottom 5=39332467330881 := split63.2.1
example : upper 5=65628995799 := split63.2.2
example : ¬Live 5 := table16 (by decide) (by decide)
example : ¬Live 17 := upper17
example : rebate 2=3 ∧ rebate 4=8 ∧ rebate 6=15 := by decide
example : rebate 14=63 := square_gain 7
example : ∀ n, Extra n 524285 → n≠2*524285+1 → n+1∣Nat.lcmUpto 524285 :=
  fun _ => no_exception_below (by decide) (by decide) (by decide)
set_option exponentiation.threshold 6200
example : ∀ n, Extra n 3073 → n < 2^(2*3073-30) :=
  fun _ hit => square_saved (d:=4) (by decide) (by decide) hit (by decide)
LEAN
lean -s65536 -j1 -DwarningAsError=true Good.lean
echo "PASS 24 controls"
for n in Double Small Seventeen Full Backwards PlusOne Half Mixed SmallBlock;do
  cat > "$n.lean" <<'LEAN'
import ParityLaw
open Window.Block Window.K Window.Warning
LEAN
done
echo 'example : 24∣Nat.lcmUpto 3*2 := by decide +kernel' >> Double.lean
echo 'example : 11<(2:ℕ)^(2*5-7) := by decide' >> Small.lean
echo 'example : stepCount 4=16 := by rw [gap31.1];decide' >> Seventeen.lean
echo 'example : (ways (position 3 65) (limit 3)).trailingZeros=30 := by rw [short_17.2];decide' >> Full.lean
echo 'example : bottom 5≤upper 5 := by rw [split63.2.1,split63.2.2];decide' >> Backwards.lean
echo 'example : rebate 14=64 := by rw [show rebate 14=63 from square_gain 7];decide' >> PlusOne.lean
echo 'example : position 3 65=31 := by rw [short_17.1];decide' >> Half.lean
echo 'example : FitsSlope 2 1 2 := by rw [equal_parity (by decide)];decide' >> Mixed.lean
echo 'example : ¬FitsSlope 1 1 2 := by rw [exact_scope (by decide)];decide' >> SmallBlock.lean
for n in Double Small Seventeen Full Backwards PlusOne Half Mixed SmallBlock;do
  if lean -j1 -DwarningAsError=true "$n.lean" > "$n.log" 2>&1;then echo "Unexpected acceptance $n";exit 1;fi
  grep -q 'decide.*proved that the proposition' "$n.log" || { head -c 445 "$n.log";exit 1; }
  echo "Rejected $n";head -c 155 "$n.log";echo
done
