#!/usr/bin/env bash
set -euo pipefail
: "${TESTDIR:?new folder with compiled modules on LEAN_PATH}"
cd "$TESTDIR"
set -C
cat > Good.lean <<'LEAN'
import InsideAudit
open Window.Inside Window.K Window.Warning Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
example : Extra 33 16 := halfway 16
example : ¬PrimeHit 33 := by
  rintro ⟨_,b,h,e⟩
  exact no_halfway h e rfl
example : ¬LargeBase 33 := fun h => (large_fact h).1.2 rfl
example : Extra 23 3 := by rw [power_iff];exact ⟨by decide,11,by rw [←show (along 23 3).2=ways 23 3 by rw [along_exact]];decide +kernel⟩
example : Extra 90 2 := by rw [power_iff];exact ⟨by decide,12,by rw [←show (along 90 2).2=ways 90 2 by rw [along_exact]];decide +kernel⟩
example : ∀ n, ways n 16≠2^1218083957 := first_fails
example : ∀ n, ways n 16≠2^16771074169 := second_fails
example : ∀ n, 16<n → ∀ b, Nat.Prime b → ways n 16=2^b → n%16=1 :=
  fun _ h _ p e => (attributes h p e).1
example : ∀ x y, PrimeHit x → PrimeHit y → x=y := fun _ _ => one_slot
example : fee 0=1 := by decide +kernel
example : fee 2=2 := by decide +kernel
example : fee 3=3 := by decide +kernel
example : fee 15=45045 := by decide +kernel
example : fee 16=1680 := constants.2
example : fee 17=765765 := by decide +kernel
example : base 16=1 ∧ base 17=0 := by decide
example : window 16=1058400 := price_example.2
example : charge 3359 16=1680 := fee16_first.1
example : charge 1679 16=336 := by
  rw [charge,←show (along 1679 16).2=ways 1679 16 by rw [along_exact]]
  decide +kernel
example : ∃ n, 1700000≤n ∧ n<1700000+window 16 ∧ charge n 16=42 :=
  (range_iff ..).mpr (constants.2.symm ▸ (by decide : 42∣1680))
example : ∀ n≥1000000, 1680 * ways n 16 ≡ 1680 [MOD n+1] :=
  (all_sixteen ..).mpr ⟨dvd_refl _,rfl⟩
example : ¬(∀ n≥1000000, 840 * ways n 16 ≡ 840 [MOD n+1]) := by
  rw [all_sixteen];decide
example : ¬(∀ n≥1000000, 1680 * ways n 16 ≡ 0 [MOD n+1]) := by
  rw [all_sixteen];decide
example : ∀ k, Window.Inside.row k → ¬Extra 98 k := fun _ h =>
  (mismatch (n:=98) (t:=1) h (by decide) (by decide)).2.2.2
example : ways 98 17 ≡ 2^1 [MOD 3] :=
  (mismatch (n:=98) (k:=17) (t:=1) (by unfold Window.Inside.row;decide) (by decide) (by decide)).1
example : ways 98 17 ≡ 2^6 [MOD 11] :=
  (mismatch (n:=98) (k:=17) (t:=1) (by unfold Window.Inside.row;decide) (by decide) (by decide)).2.1
example : ways 494 17 ≡ 2^10 [MOD 33] :=
  (clock_iff (k:=17) (t:=5) (n:=494) (by unfold Window.Inside.row;decide) (by decide) 10).mpr (by decide)
example : 2^32%19=6 := by decide
example : 2^(1218083957%18)%19=10 := by decide
example : 2^(16771074169%28)%29=21 := by decide
example : 99∣Nat.lcmUpto 17 / 2 := by decide +kernel
example : ¬PrimeHit 3359 := by
  rintro ⟨lt,b,p,e⟩
  exact (by decide : 3359%16≠1) (attributes lt p e).1
LEAN
lean -s65536 -j1 -DwarningAsError=true Good.lean
echo "PASS 32 examples"
cat > Short.lean <<'LEAN'
import InsideAudit
open Window.Inside Window.K Window.Warning Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
example : 1680∣840 := by decide +kernel
LEAN
cat > Zero.lean <<'LEAN'
import InsideAudit
open Window.Inside Window.K Window.Warning Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
example : base 16=0 := by decide +kernel
LEAN
cat > Both.lean <<'LEAN'
import InsideAudit
open Window.Inside Window.K Window.Warning Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
example : fee 17=1680 := by decide +kernel
LEAN
cat > Count.lean <<'LEAN'
import InsideAudit
open Window.Inside Window.K Window.Warning Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
example : fee 16=720720 := by decide +kernel
LEAN
cat > Move.lean <<'LEAN'
import InsideAudit
open Window.Inside Window.K Window.Warning Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
example : window 16=1058399 := by rw [price_example.2];decide +kernel
LEAN
cat > First.lean <<'LEAN'
import InsideAudit
open Window.Inside Window.K Window.Warning Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
example : (along 1679 16).2%5≠1 := by decide +kernel
LEAN
cat > Three.lean <<'LEAN'
import InsideAudit
open Window.Inside Window.K Window.Warning Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
example : (along 98 17).2%3=1 := by decide +kernel
LEAN
cat > Eleven.lean <<'LEAN'
import InsideAudit
open Window.Inside Window.K Window.Warning Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
example : (along 98 17).2%11=2 := by decide +kernel
LEAN
cat > Nineteen.lean <<'LEAN'
import InsideAudit
open Window.Inside Window.K Window.Warning Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
example : 2^(1218083957%18)%19=9 := by decide +kernel
LEAN
cat > TwentyNine.lean <<'LEAN'
import InsideAudit
open Window.Inside Window.K Window.Warning Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
example : 2^(16771074169%28)%29=20 := by decide +kernel
LEAN
cat > Trivial.lean <<'LEAN'
import InsideAudit
open Window.Inside Window.K Window.Warning Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
example : Nat.Prime 32 := by decide +kernel
LEAN
cat > ExtraPower.lean <<'LEAN'
import InsideAudit
open Window.Inside Window.K Window.Warning Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
example : (along 494 17).2%33=2 := by decide +kernel
LEAN
for n in Short Zero Both Count Move First Three Eleven Nineteen TwentyNine Trivial ExtraPower;do
  if lean -s65536 -j1 -DwarningAsError=true "$n.lean" > "$n.log" 2>&1;then echo "Unexpected acceptance $n";exit 1;fi
  grep -q 'decide.*proved that the proposition' "$n.log" || { head -c 445 "$n.log";exit 1; }
  echo "Rejected $n";head -c 220 "$n.log";echo
done
