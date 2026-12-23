#!/usr/bin/env bash
set -euo pipefail
: "${TESTDIR:?fresh directory with the compiled modules on LEAN_PATH}"
cd "$TESTDIR"
set -C
cat > Good.lean <<'LEAN'
import FirstBand
open Window.High Window.Block Window.Warning Window.K
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
example : climb 4 1 9=161793 := by decide +kernel
example : climb 4 1 10=1210369 := at_seventeen.1
example : Exit 4 1 10 := at_seventeen.2
example : climb 4 4 22=143232577 := by decide +kernel
example : climb 4 4 23=411668033 := at_twenty_three.1
example : Exit 4 4 23 := at_twenty_three.2
example : Receipt 4 1 9 1210369 := by decide +kernel
example : Receipt 4 4 22 411668033 := by decide +kernel
example : Qualifies 3 2 3 := by rw [eleven_exact];decide
example : Qualifies 3 2 4067 := by rw [eleven_exact];decide
example : Qualifies 3 2 4099 := by rw [eleven_exact];decide
example : ¬Qualifies 3 2 1 := by rw [eleven_exact];decide
example : (along 32535 11).2.trailingZeros=22 := eleven_wrong.1
example : (along 32791 11).2.trailingZeros=25 := eleven_wrong.2.1
example : mark 1 3 1%4=2 ∧ mark 2 3 1%4=0 := by decide +kernel
example : mark 1 5 1%4=0 ∧ mark 2 5 1%4=2 := by decide +kernel
example : splitAtBit ((along 23 11).2) (3*(along 7 11).2) 7 := by unfold splitAtBit;decide +kernel
example : splitAtBit ((along 47 23).2) (3*(along 15 23).2) 15 := by unfold splitAtBit;decide +kernel
example : clears 47 23 (2^46) := by decide +kernel
example : ¬clears 47 23 (2^47) := by decide +kernel
example : clears 0 0 1 ∧ ¬clears 0 0 0 := by decide +kernel
example : clears 3 7 8 ∧ ¬clears 3 7 16 := by decide +kernel
example : Extra 23 3 := exception_is_real.1
example : ¬24∣Nat.lcmUpto 3/2 := by decide +kernel
example : Sealed 17 := covered 17 (by decide) (by decide) (by decide)
example : Sealed 1023 := covered 1023 (by decide) (by decide) (by decide)
example : Extra 2047 1023 := halfway _
example : ∀ n, Extra n 1023 → n≠2047 → n+1∣Nat.lcmUpto 1023/2 :=
  fun _ => drop_top (by decide) (by decide) (by decide)
example : Nat.lcmUpto 17/2=6126120 := by decide +kernel
LEAN
lean -s65536 -j1 -DwarningAsError=true Good.lean
echo "PASS 29 controls"
for n in Early Late LostBit Moved Flip Turn Digit Ceiling FalsePositive Shallow Empty;do
  cat > "$n.lean" <<'LEAN'
import FirstBand
open Window.High Window.Block Window.Warning Window.K
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
LEAN
done
echo 'example : climb 4 1 9=1210369 := by decide' >> Early.lean
echo 'example : climb 4 4 23=143232577 := by decide' >> Late.lean
echo 'example : Receipt 4 1 9 1210368 := by decide' >> LostBit.lean
echo 'example : Receipt 4 4 21 411668033 := by decide' >> Moved.lean
echo 'example : mark 1 5 1%4=2 := by decide' >> Flip.lean
echo 'example : mark 2 5 1%4=0 := by decide' >> Turn.lean
echo 'example : (along 32791 11).2.trailingZeros=22 := by decide' >> Digit.lean
echo 'example : 32792∣Nat.lcmUpto 11 := by decide' >> Ceiling.lean
echo 'example : clears 32535 11 (2^23) := by decide' >> FalsePositive.lean
echo 'example : clears 47 23 (2^47) := by decide' >> Shallow.lean
echo 'example : clears 0 0 0 := by decide' >> Empty.lean
for n in Early Late LostBit Moved Flip Turn Digit Ceiling FalsePositive Shallow Empty;do
  if lean -j1 -DwarningAsError=true "$n.lean" > "$n.log" 2>&1;then echo "Unexpected acceptance $n";exit 1;fi
  grep -q 'decide.*proved that the proposition' "$n.log" || { head -c 445 "$n.log";exit 1; }
  echo "Rejected $n";head -c 155 "$n.log";echo
done
