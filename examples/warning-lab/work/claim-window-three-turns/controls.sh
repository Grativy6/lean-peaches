#!/usr/bin/env bash
set -euo pipefail
: "${TESTDIR:?new directory with compiled modules on LEAN_PATH}"
cd "$TESTDIR"
set -C
cat > Good.lean <<'LEAN'
import TurnAudit
open Window.Three Window.Prefix Window.K Window.Warning Window.Exponents Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 32768
example : Nat.lcmUpto 71=nextPeriod := constants.2.1
example : extra%initialPeriod=16 ∧ extra/initialPeriod=18 := by decide +kernel
example : twin%initialPeriod=16 ∧ twin/initialPeriod=17 := by decide +kernel
example : turns nextPeriod 5751=3 := split_period.1
example : turns nextPeriod 1620=3 ∧ turns nextPeriod 162=3 := by decide +kernel
example : turns nextPeriod 71=1 := by decide +kernel
example : turns 0 7=1 := by decide +kernel
example : commonTurns (∅ : Finset ℕ) nextPeriod id=1 := by decide +kernel
example : commonTurns {162,1620,5751} nextPeriod id=3 := by decide +kernel
example : ¬5751∣nextPeriod ∧ 5751∣nextPeriod*3 := by decide +kernel
example : reading nextPeriod 11503 extra 2387 := precisely_three.mpr (.inr (.inl rfl))
example : ¬reading nextPeriod 11503 extra 16 := by rw [precisely_three];decide
example : Forces 9857 initialPeriod := earlier
example : ¬Forces 11502 nextPeriod := before_cut
example : Forces 11503 nextPeriod := after_cut
example : Forces 12497 nextPeriod := price71.mpr (by decide)
example : nineteen 11502 nextPeriod extra := exactly_nineteen
example : ∀ j ∈ Icc 71 82, ¬Forces 11502 (Nat.lcmUpto j) := by
  intro j h;rw [all_twelve (mem_Icc.mp h).1 (mem_Icc.mp h).2];decide
example : ∀ j ∈ Icc 71 82, Forces 11503 (Nat.lcmUpto j) := by
  intro j h;rw [all_twelve (mem_Icc.mp h).1 (mem_Icc.mp h).2]
example : canFollow 162 1 := path_one
example : ¬canFollow 163 1 := first_loss
example : canFollow 1620 2 := path_two
example : ¬canFollow 1621 2 := second_loss
example : canFollow 11502 0 := path_zero
example : ¬canFollow 11503 0 := final_loss
example : target 11502 extra 10441 := only_one_before.mpr rfl
example : ¬target 11502 extra 2387 := by rw [only_one_before];decide
example : transmits 162 2 := (Window.Three.exact_bits (by decide)).mpr (by decide)
example : ¬transmits 162 1 := by rw [Window.Three.exact_bits (by decide)];decide
example : transmits 163 1 := (Window.Three.exact_bits (by decide)).mpr (by decide)
example : ¬transmits 1620 0 := by rw [Window.Three.exact_bits (by decide)];decide
example : transmits 1621 0 := (Window.Three.exact_bits (by decide)).mpr (by decide)
example : transmits 11502 0 := (Window.Three.exact_bits (by decide)).mpr (by decide)
example : remaining 11503=∅ := by decide +kernel
example : sample%1621=16 ∧ sample%11503=2874 := by decide +kernel
example : 2^5751%11503=1 ∧ 2^1917%11503≠1 ∧ 2^81%11503≠1 := by decide +kernel
example : Extra 33 16 := halfway 16
example : ¬Extra 16 16 := by rw [power_iff];omega
LEAN
lean -j1 -s65536 -DwarningAsError=true Good.lean
echo "PASS 38 examples"
cat > One.lean <<'LEAN'
import TurnAudit
open Window.Three Window.Prefix Window.K Window.Warning Window.Exponents Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 32768
example : turns nextPeriod 5751=1 := by decide +kernel
LEAN
cat > Two.lean <<'LEAN'
import TurnAudit
open Window.Three Window.Prefix Window.K Window.Warning Window.Exponents Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 32768
example : 5751∣nextPeriod*2 := by decide +kernel
LEAN
cat > Removed.lean <<'LEAN'
import TurnAudit
open Window.Three Window.Prefix Window.K Window.Warning Window.Exponents Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 32768
example : extra / initialPeriod=17 := by decide +kernel
LEAN
cat > Earlier.lean <<'LEAN'
import TurnAudit
open Window.Three Window.Prefix Window.K Window.Warning Window.Exponents Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 32768
example : (remaining 162).card=2 := by decide +kernel
LEAN
cat > Later.lean <<'LEAN'
import TurnAudit
open Window.Three Window.Prefix Window.K Window.Warning Window.Exponents Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 32768
example : (remaining 163).card=3 := by decide +kernel
LEAN
cat > Mistake.lean <<'LEAN'
import TurnAudit
open Window.Three Window.Prefix Window.K Window.Warning Window.Exponents Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 32768
example : (remaining 1621).card=2 := by decide +kernel
LEAN
cat > Empty.lean <<'LEAN'
import TurnAudit
open Window.Three Window.Prefix Window.K Window.Warning Window.Exponents Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 32768
example : remaining 11502=∅ := by decide +kernel
LEAN
cat > Left.lean <<'LEAN'
import TurnAudit
open Window.Three Window.Prefix Window.K Window.Warning Window.Exponents Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 32768
example : (remaining 11503).card=1 := by decide +kernel
LEAN
cat > Twelve.lean <<'LEAN'
import TurnAudit
open Window.Three Window.Prefix Window.K Window.Warning Window.Exponents Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 32768
example : see card11503 (travel extra 2)=true := by decide +kernel
LEAN
cat > First.lean <<'LEAN'
import TurnAudit
open Window.Three Window.Prefix Window.K Window.Warning Window.Exponents Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 32768
example : see card1621 (travel twin 0)=true := by decide +kernel
LEAN
cat > Third.lean <<'LEAN'
import TurnAudit
open Window.Three Window.Prefix Window.K Window.Warning Window.Exponents Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 32768
example : see card11503 (travel twin 2)=true := by decide +kernel
LEAN
cat > Swap.lean <<'LEAN'
import TurnAudit
open Window.Three Window.Prefix Window.K Window.Warning Window.Exponents Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 32768
example : ∀ p∈List.range 3, see card11503 (travel twin p)=see card1621 (travel twin p) := by decide +kernel
LEAN
cat > Single.lean <<'LEAN'
import TurnAudit
open Window.Three Window.Prefix Window.K Window.Warning Window.Exponents Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 32768
example : (List.range 3).map (value card11503 extra)=[10441,10441,10441] := by decide +kernel
LEAN
cat > OffByOne.lean <<'LEAN'
import TurnAudit
open Window.Three Window.Prefix Window.K Window.Warning Window.Exponents Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 32768
example : (remaining 1620).card=1 := by decide +kernel
LEAN
cat > Shared.lean <<'LEAN'
import TurnAudit
open Window.Three Window.Prefix Window.K Window.Warning Window.Exponents Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 32768
example : commonTurns {162,1620,5751} nextPeriod id=9 := by decide +kernel
LEAN
cat > Fewer.lean <<'LEAN'
import TurnAudit
open Window.Three Window.Prefix Window.K Window.Warning Window.Exponents Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 32768
example : width (remaining 162).card=1 := by decide +kernel
LEAN
cat > Phase.lean <<'LEAN'
import TurnAudit
open Window.Three Window.Prefix Window.K Window.Warning Window.Exponents Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 32768
example : phase witnessB=1 := by decide +kernel
LEAN
for n in One Two Removed Earlier Later Mistake Empty Left Twelve First Third Swap Single OffByOne Shared Fewer Phase;do
  if lean -s65536 -j1 -DwarningAsError=true "$n.lean" > "$n.log" 2>&1;then echo "Unexpected acceptance $n";exit 1;fi
  grep -q 'decide.*proved that the proposition' "$n.log" || { head -c 500 "$n.log";exit 1; }
  echo "Rejected $n";head -c 225 "$n.log";echo
done
