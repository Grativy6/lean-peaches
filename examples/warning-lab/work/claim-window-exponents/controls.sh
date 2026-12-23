#!/usr/bin/env bash
set -euo pipefail
: "${TESTDIR:?new directory with compiled modules on LEAN_PATH}"
cd "$TESTDIR"
set -C
cat > Good.lean <<'LEAN'
import FinalAudit
open Window.Exponents Window.K Window.Warning Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1100000
example : Extra 33 16 := halfway 16
example : ¬Extra 16 16 := by rw [power_iff];omega
example : (along 17 16).2=131071 := by decide +kernel
example : Extra 23 3 := by rw [power_iff];exact ⟨by decide,11,by rw [←show (along 23 3).2=ways 23 3 by rw [along_exact]];decide +kernel⟩
example : Extra 90 2 := by rw [power_iff];exact ⟨by decide,12,by rw [←show (along 90 2).2=ways 90 2 by rw [along_exact]];decide +kernel⟩
example : Tight 720720 := anchor
example : Tight period := Window.Exponents.main
example : period=Nat.lcmUpto 32 := thirty_two_period.symm
example : 720720∣period := by decide
example : period/17=8494326640800 := by decide
example : period/32=4512611027925 := by decide
example : original 32 := Or.inr rfl
example : ¬original 17 := by unfold original;decide
example : tags.length=18 := by decide +kernel
example : (List.range 33).filter (wanted.testBit ·) = List.range 17 ++ [32] := by decide +kernel
example : 33∣period ∧ 36∣period := by decide
example : Observed 16 period (period+32) :=
  visible (by unfold original;decide)
example : ¬Observed 16 period 17 := fun o =>
  (by unfold original;decide : ¬original (17%period)) (Window.Exponents.main _ o)
example : ∀ n, n.log2+1 ≤ 9025222055852 → (Extra n 16 ↔ n=33) :=
  fun _ h => only_33 h
example : ∀ n, Extra n 16 → n≠33 → 1128152756982 ≤ (n.log2+8)/8 :=
  fun _ h e => Window.Exponents.bytes h e
example : 8*1128152756981 < 9025222055853 := by decide
example : 8*1128152756982 ≥ 9025222055853 := by decide
example : ∀ n b : ℕ, (∑ j∈range 17,n.choose j)=2^b → (b%period≤16 ∨ b%period=32) :=
  fun n b => ordinary (n:=n) (b:=b)
example : ∀ n e : ℕ, (∑ j∈range 17,n.choose j)≠2^(17*23^e) :=
  fun n e => missing_band (p:=23) (by decide) (by decide) (by decide) n e
example : ∀ n e : ℕ, (∑ j∈range 17,n.choose j)≠2^(31*2^e) :=
  fun n e => missing_band (p:=2) (by decide) (by decide) (by decide) n e
example : (primesLeft 17).card=10 := by decide +kernel
example : (primesLeft 18).card=11 := by decide +kernel
example : (primesLeft 25).card=10 := by decide +kernel
example : from_row 7=some 7 := by decide +kernel
example : from_row 17=some 7 := by decide +kernel
example : from_row 18=some 7 := by decide +kernel
example : from_row 19=none := by decide +kernel
example : from_row 33=some 32 := by decide +kernel
example : from_row 34=some 32 := by decide +kernel
example : rowOK 16 29 support29 0 29=true := by decide +kernel
example : columnOK 29 support29 gate29.mask 0 28=true := by decide +kernel
example : stackBits 720720 set0=wanted := by decide +kernel
example : adds 720720 2 set1=true := by decide +kernel
example : adds 720720 2 []=false := by decide +kernel
example : ¬Enough period 36 1000000 := too_short (by decide) (by decide) (by decide) _
example : Enough period 37 1000000 := (all_costs _).2.2.2.1.2
example : ¬Enough period (2^10000) 1000000 := blind (by decide) _ _
LEAN
lean -j1 -s65536 -DwarningAsError=true Good.lean
echo "PASS 42 examples"
cat > Seventeen.lean <<'LEAN'
import FinalAudit
open Window.Exponents Window.K Window.Warning Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1100000
example : wanted.testBit 17=true := by decide +kernel
LEAN
cat > Forgotten.lean <<'LEAN'
import FinalAudit
open Window.Exponents Window.K Window.Warning Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1100000
example : wanted.testBit 32=false := by decide +kernel
LEAN
cat > Endpoint.lean <<'LEAN'
import FinalAudit
open Window.Exponents Window.K Window.Warning Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1100000
example : wanted.testBit 16=false := by decide +kernel
LEAN
cat > Ans.lean <<'LEAN'
import FinalAudit
open Window.Exponents Window.K Window.Warning Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1100000
example : from_row 17=some 17 := by decide +kernel
LEAN
cat > No.lean <<'LEAN'
import FinalAudit
open Window.Exponents Window.K Window.Warning Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1100000
example : from_row 19=some 0 := by decide +kernel
LEAN
cat > Shared.lean <<'LEAN'
import FinalAudit
open Window.Exponents Window.K Window.Warning Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1100000
example : from_row 34=some 34 := by decide +kernel
LEAN
cat > Loop.lean <<'LEAN'
import FinalAudit
open Window.Exponents Window.K Window.Warning Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1100000
example : 2^27%29=1 := by decide +kernel
LEAN
cat > Image.lean <<'LEAN'
import FinalAudit
open Window.Exponents Window.K Window.Warning Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1100000
example : rowOK 16 29 0 0 29=true := by decide +kernel
LEAN
cat > Missing.lean <<'LEAN'
import FinalAudit
open Window.Exponents Window.K Window.Warning Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1100000
example : columnOK 29 support29 0 0 28=true := by decide +kernel
LEAN
cat > Table.lean <<'LEAN'
import FinalAudit
open Window.Exponents Window.K Window.Warning Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1100000
example : adds 720720 2 []=true := by decide +kernel
LEAN
cat > Letter.lean <<'LEAN'
import FinalAudit
open Window.Exponents Window.K Window.Warning Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1100000
example : (primesLeft 31).card=9 := by decide +kernel
LEAN
cat > Bit.lean <<'LEAN'
import FinalAudit
open Window.Exponents Window.K Window.Warning Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1100000
example : 8*1128152756981≥9025222055853 := by decide +kernel
LEAN
cat > Fraction.lean <<'LEAN'
import FinalAudit
open Window.Exponents Window.K Window.Warning Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1100000
example : period/17=864 := by decide +kernel
LEAN
for n in Seventeen Forgotten Endpoint Ans No Shared Loop Image Missing Table Letter Bit Fraction;do
  if lean -s65536 -j1 -DwarningAsError=true "$n.lean" > "$n.log" 2>&1;then echo "Unexpected acceptance $n";exit 1;fi
  grep -q 'decide.*proved that the proposition' "$n.log" || { head -c 500 "$n.log";exit 1; }
  echo "Rejected $n";head -c 225 "$n.log";echo
done
