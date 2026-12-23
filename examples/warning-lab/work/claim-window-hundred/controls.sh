#!/usr/bin/env bash
set -euo pipefail
: "${TESTDIR:?new directory with compiled modules on LEAN_PATH}"
cd "$TESTDIR"
set -C
cat > Good.lean <<'LEAN'
import FinalAudit
open Window.Exponents Window.K Window.Warning Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 16384
example : Extra 33 16 := halfway 16
example : ¬Extra 16 16 := by rw [power_iff];omega
example : Tight (Nat.lcmUpto 100) := at_hundred
example : ceiling/period=482816203844264976316501038 := by decide +kernel
example : (ceiling/16+3)=floorBits := by rfl
example : floorBits=4357523451857029822783363058457018972303 := by decide +kernel
example : ∀ n, n.log2+1<floorBits → (Extra n 16 ↔ n=33) := fun _ h => through h
example : 8*544690431482128727847920382307127371537<floorBits := by decide +kernel
example : 8*544690431482128727847920382307127371538≥floorBits := by decide +kernel
example : original (ceiling%ceiling) := by unfold original;decide +kernel
example : ¬original 17 := by unfold original;decide
example : Observed 16 ceiling (2*ceiling+32) := visible (by unfold original; decide +kernel)
example : ¬Observed 16 ceiling (ceiling+31) := fun h =>
  (by unfold original;decide +kernel : ¬original ((ceiling+31)%ceiling)) (proved _ h)
example : Eligible 17 := by unfold Eligible;decide
example : Eligible 100 := by unfold Eligible;decide
example : ¬Eligible 32 := by unfold Eligible;decide
example : Priced 17 (ceiling/17) := at_seventeen.2.1
example : ¬Priced 17 1 := by rw [priced_iff (by unfold Eligible;decide)];decide +kernel
example : Priced 32 1 := visible (by unfold original;decide +kernel)
example : (ceiling/17).primeFactors.card=24 := at_seventeen.2.2
example : (ceiling/18).primeFactors.card=25 := by rw [seen_baseline (by unfold Eligible;decide)];decide +kernel
example : ∀ n e : ℕ, (∑ j∈range 17,n.choose j)≠2^(100*17^e) :=
  no_prime (by unfold Eligible;decide) (by decide)
example : block 15 149 (2^210) ink149 0 149=true := by decide +kernel
example : block 15 149 (2^210) 0 0 149=false := by decide +kernel
example : rejects group1 period 37 initial=true := by decide +kernel
example : rejects [] period 37 initial=false := by decide +kernel
example : answer 1 six=1 := by decide +kernel
example : answer 0 six=0 := by decide +kernel
example : answer 32 six=32 := by decide +kernel
example : answer (3*ceiling+1) six=1 := by decide +kernel
example : answer (ceiling+16) six=16 := by decide +kernel
example : answer 17 six=1 := by decide +kernel
example : seen 1 six=firstSix := by decide +kernel
example : depth six=6 := table.1
example : Fixed ceiling eleven := enough_fixed proved Window.Hundred.prices.2.2
example : ByGcd ceiling codeBase := (gcd_price proved (by decide) Window.Hundred.prices.2.2).mpr (dvd_refl _)
example : ¬ByGcd ceiling 720720 := by rw [gcd_price proved (by decide) Window.Hundred.prices.2.2];decide +kernel
example : ∀ T, farQuiz ceiling 1000000000000 T → 6≤depth T :=
  fun T h => (prices_at_infinity _).2.2 ⟨T,h,rfl⟩
example : coreIDs.card=169 := roster.1
example : (insert 739 coreIDs).card=170 := by rw [card_insert_of_notMem roster.2.1,roster.1]
example : sufficient (insert 821 coreIDs) := sufficient_iff.mpr
  ⟨subset_insert ..,Or.inr (mem_insert_self ..)⟩
example : ¬sufficient coreIDs := by rw [sufficient_iff];simp only [roster.2.1,roster.2.2.1,or_self,and_false,not_false_eq_true]
example : keep coreIDs 40811926963734132974361254010914519155200 :=
  core_screen.mpr (by decide +kernel)
example : (failures 40811926963734132974361254010914519155200).toFinset = {739,821} := by decide +kernel
example : failures 32=[] := by decide +kernel
example : (labels17.toFinset \ initial.toFinset).card=5 := five_left.1
LEAN
lean -j1 -s65536 -DwarningAsError=true Good.lean
echo "PASS 46 examples"
cat > Saturated.lean <<'LEAN'
import FinalAudit
open Window.Exponents Window.K Window.Warning Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 16384
example : (along 16 16).2=65535 := by decide +kernel
LEAN
cat > Money.lean <<'LEAN'
import FinalAudit
open Window.Exponents Window.K Window.Warning Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 16384
example : ceiling/17=ceiling := by decide +kernel
LEAN
cat > Ring.lean <<'LEAN'
import FinalAudit
open Window.Exponents Window.K Window.Warning Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 16384
example : (ceiling+17)%ceiling=32 := by decide +kernel
LEAN
cat > Byte.lean <<'LEAN'
import FinalAudit
open Window.Exponents Window.K Window.Warning Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 16384
example : 8*544690431482128727847920382307127371537≥floorBits := by decide +kernel
LEAN
cat > Empty.lean <<'LEAN'
import FinalAudit
open Window.Exponents Window.K Window.Warning Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 16384
example : rejects [] period 37 initial=true := by decide +kernel
LEAN
cat > Mask.lean <<'LEAN'
import FinalAudit
open Window.Exponents Window.K Window.Warning Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 16384
example : block 15 149 (2^210) 0 0 1=true := by decide +kernel
LEAN
cat > Digit.lean <<'LEAN'
import FinalAudit
open Window.Exponents Window.K Window.Warning Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 16384
example : packed 2 3 2/2^2=7 := by decide +kernel
LEAN
cat > Six.lean <<'LEAN'
import FinalAudit
open Window.Exponents Window.K Window.Warning Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 16384
example : depth six≤5 := by decide +kernel
LEAN
cat > One.lean <<'LEAN'
import FinalAudit
open Window.Exponents Window.K Window.Warning Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 16384
example : (seen 1 six).card=5 := by decide +kernel
LEAN
cat > Missing.lean <<'LEAN'
import FinalAudit
open Window.Exponents Window.K Window.Warning Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 16384
example : answer 32 six=0 := by decide +kernel
LEAN
cat > Eleven.lean <<'LEAN'
import FinalAudit
open Window.Exponents Window.K Window.Warning Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 16384
example : eleven.card=10 := by decide +kernel
LEAN
cat > Gcd.lean <<'LEAN'
import FinalAudit
open Window.Exponents Window.K Window.Warning Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 16384
example : Nat.gcd 16 720720≠Nat.gcd 32 720720 := by decide +kernel
LEAN
cat > Reminder.lean <<'LEAN'
import FinalAudit
open Window.Exponents Window.K Window.Warning Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 16384
example : answer 17 six=17 := by decide +kernel
LEAN
cat > Lost.lean <<'LEAN'
import FinalAudit
open Window.Exponents Window.K Window.Warning Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 16384
example : ((Nat.primesLE 100).filter fun p => ¬highest 100 p∣17).card=25 := by decide +kernel
LEAN
cat > NoFive.lean <<'LEAN'
import FinalAudit
open Window.Exponents Window.K Window.Warning Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 16384
example : (labels17.toFinset \ initial.toFinset).card=4 := by decide +kernel
LEAN

cat > Alone.lean <<'LEAN'
import FinalAudit
open Window.Exponents Window.K Window.Warning Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 16384
example : (failures 40811926963734132974361254010914519155200).toFinset = {739} := by decide +kernel
LEAN

cat > Narrow.lean <<'LEAN'
import FinalAudit
open Window.Exponents Window.K Window.Warning Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 16384
example : coreIDs.card=170 := by decide +kernel
LEAN
for n in NoFive Alone Narrow Saturated Money Ring Byte Empty Mask Digit Six One Missing Eleven Gcd Reminder Lost;do
  if lean -s65536 -j1 -DwarningAsError=true "$n.lean" > "$n.log" 2>&1;then echo "Unexpected acceptance $n";exit 1;fi
  grep -q 'decide.*proved that the proposition' "$n.log" || { head -c 500 "$n.log";exit 1; }
  echo "Rejected $n";head -c 225 "$n.log";echo
done
