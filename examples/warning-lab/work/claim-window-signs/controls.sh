#!/usr/bin/env bash
set -euo pipefail
: "${TESTDIR:?fresh directory with compiled modules on LEAN_PATH}"
cd "$TESTDIR"
set -C
cat > Good.lean <<'LEAN'
import SignAudit
open Window.Signs Window.Warning Window.K Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 600000
example : PowerHit 33 := first
example : ¬PowerHit 16 := by intro h;have := h.1;omega
example : ∀ n, PowerHit n → 3∣n → n=33 := fun _ u => (read_one u).mp
example : ∀ n, PowerHit n → n≠33 → n%6435=1 := fun _ u v => (ending u v).2
example : ∀ n, PowerHit n → n≠33 → n%16=1 := fun _ u v => (ending u v).1
example : Extra 7 1 := (one_iff _).mpr ⟨3,by decide,by decide⟩
example : Extra 90 2 := by rw [power_iff];exact ⟨by decide,12,by rw [←show (along 90 2).2=ways 90 2 by rw [along_exact]];decide +kernel⟩
example : Extra 23 3 := by rw [power_iff];exact ⟨by decide,11,by rw [←show (along 23 3).2=ways 23 3 by rw [along_exact]];decide +kernel⟩
example : ways 33 16=2^(2^5) := (odd_half 16).1
example : (along 33 16).2%33 = 4 := by decide +kernel
example : shadow 1=102 := by decide +kernel
example : shadow 7=204 := by decide +kernel
example : bright 7=bright 15 := by decide +kernel
example : bit 7=0 ∧ bit 11=1 ∧ bit 13=1 := by decide
example : List.length (readBack 204)=2 := by decide
example : keeps 964 := five.1
example : bill 964=5 := five.2
example : ¬ keeps 960 := fewer 960 (by decide +kernel)
example : ¬ keeps 900 := fewer 900 (by decide +kernel)
example : ¬ keeps 452 := fewer 452 (by decide +kernel)
example : check 0=true := every (by decide)
example : check 6434=true := every (by decide)
example : rest 1 2=0 := by decide +kernel
example : rest 77 2=19 := by decide +kernel
example : rest 15 16=5461 := by decide +kernel
example : rest 14 15=8191 := by decide +kernel
example : 2^8191%573371=563303 := by decide +kernel
example : verifies 573371 16 563303 reject573371_563303=true := reject573371_563303_checked
example : ∀ n a : ℕ, 1≤a → ways n 16≠2^(8191^a) := cutoff8191
example : ∀ n a : ℕ, 8≤a → ways n 16≠2^(2^a) := cutoff2
example : ∀ n a : ℕ, 3≤a → ways n 16≠2^(13^a) := cutoff13
example : ¬Survives 43 15 := both43 (Or.inr rfl)
example : ¬Survives 127 1 := no_127_1
example : Set.Subsingleton {n : ℕ | PowerHit n ∧ n≠33} := no_second
LEAN
lean -j1 -s65536 -DwarningAsError=true Good.lean
echo "PASS 34 examples"
cat > Early.lean <<'LEAN'
import SignAudit
open Window.Signs Window.Warning Window.K Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 600000
example : (along 33 16).2≠2^(2^5) := by decide +kernel
LEAN
cat > Ends.lean <<'LEAN'
import SignAudit
open Window.Signs Window.Warning Window.K Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 600000
example : 33%16=0 := by decide +kernel
LEAN
cat > One.lean <<'LEAN'
import SignAudit
open Window.Signs Window.Warning Window.K Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 600000
example : 33%6435=1 := by decide +kernel
LEAN
cat > Twin.lean <<'LEAN'
import SignAudit
open Window.Signs Window.Warning Window.K Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 600000
example : word 7≠word 15 := by decide +kernel
LEAN
cat > Mask.lean <<'LEAN'
import SignAudit
open Window.Signs Window.Warning Window.K Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 600000
example : (word 7 &&& 1023)≠(word 15 &&& 1023) := by decide +kernel
LEAN
cat > Same.lean <<'LEAN'
import SignAudit
open Window.Signs Window.Warning Window.K Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 600000
example : shadow 7=102 := by decide +kernel
LEAN
cat > Count.lean <<'LEAN'
import SignAudit
open Window.Signs Window.Warning Window.K Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 600000
example : bill 964=4 := by decide +kernel
LEAN
cat > Price.lean <<'LEAN'
import SignAudit
open Window.Signs Window.Warning Window.K Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 600000
example : rest 14 15=8190 := by decide +kernel
LEAN
cat > Order.lean <<'LEAN'
import SignAudit
open Window.Signs Window.Warning Window.K Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 600000
example : 2^8191%573371=563302 := by decide +kernel
LEAN
cat > Target.lean <<'LEAN'
import SignAudit
open Window.Signs Window.Warning Window.K Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 600000
example : verifies 573371 16 563302 reject573371_563303=true := by decide +kernel
LEAN
cat > Digit.lean <<'LEAN'
import SignAudit
open Window.Signs Window.Warning Window.K Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 600000
example : verifies 101 16 10 (reject101_10.1,1::reject101_10.2.1,reject101_10.2.2)=true := by decide +kernel
LEAN
cat > Period.lean <<'LEAN'
import SignAudit
open Window.Signs Window.Warning Window.K Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 600000
example : 13^4%4394≠13^3%4394 := by decide +kernel
LEAN
for n in Early Ends One Twin Mask Same Count Price Order Target Digit Period;do
  if lean -s65536 -j1 -DwarningAsError=true "$n.lean" > "$n.log" 2>&1;then echo "Unexpected acceptance $n";exit 1;fi
  grep -q 'decide.*proved that the proposition' "$n.log" || { head -c 600 "$n.log";exit 1; }
  echo "Rejected $n";head -c 230 "$n.log";echo
done
