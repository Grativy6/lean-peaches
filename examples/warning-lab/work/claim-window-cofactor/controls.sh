#!/usr/bin/env bash
set -euo pipefail
: "${TESTDIR:?fresh directory with compiled modules on LEAN_PATH}"
cd "$TESTDIR"
set -C
cat > Good.lean <<'LEAN'
import CofactorAudit
open Window.Cofactor Window.Warning Window.K Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 400000
example : Tracks 33 1 := (one _).mpr Window.Signs.first
example : Tracks 33 2 := ⟨by decide,2,4,by decide,by decide,(odd_half 16).1⟩
example : 33∈rows := member.mpr (Or.inl rfl)
example : rows.ncard≤5 := totals.2.2.1
example : allRows.ncard≤5 := totals.2.2.2.2
example : Extra 7 1 := (one_iff _).mpr ⟨3,by decide,by decide⟩
example : Extra 23 3 := by rw [power_iff];exact ⟨by decide,11,by rw [←show (along 23 3).2=ways 23 3 by rw [along_exact]];decide +kernel⟩
example : Extra 90 2 := by rw [power_iff];exact ⟨by decide,12,by rw [←show (along 90 2).2=ways 90 2 by rw [along_exact]];decide +kernel⟩
example : Land 1 3 7 := one_count 7
example : ways 32767 1=2^(3*5^1) := one_count _
example : Probe 2 3 3 := ⟨7,by decide +kernel,by decide +kernel⟩
example : ¬Land 2 3 7 := by unfold Land;decide +kernel
example : ¬(∃ n, Land 2 3 n) := by
  rintro ⟨n,h⟩
  rcases le_or_gt n 3 with small|large
  · have l := ways_mono_runs 2 _ 3 small
    rw [h] at l;exact (by decide +kernel : ¬2^3 ≤ ways 3 2) l
  have l := ways_mono_runs 2 4 _ large
  rw [h] at l;exact (by decide +kernel : ¬ways 4 2 ≤ 2^3) l
example : 3∈exceptions 2 3 :=
  (at_prime (by decide : Nat.Prime 3) (by decide : 0<3) (by decide +kernel : 7∣cap 2 3)
    (by decide +kernel)).resolve_left (by unfold Land;decide +kernel)
example : ¬Probe 2 3 11 := by
  rw [probe_iff (by decide) (by decide)]
  rintro (⟨c,h⟩|bad)
  · have t := any_test h 11
    obtain ⟨s,dv,v⟩ := t
    have a : s≤14 := Nat.le_of_dvd (show 0<cap 2 3 by decide +kernel) dv
    have f : ∀ j : Fin 15, j.val∣cap 2 3 → ¬ways j.val 2 ≡ 8 [MOD 11] := by decide +kernel
    exact f ⟨s,by omega⟩ dv v
  exact (by decide +kernel : 11∉exceptions 2 3) bad
example : cap 2 3=14 := by decide +kernel
example : edge 16 2=1470 := by decide +kernel
example : ∀ x y : Fin 4, adaptive (location x)=adaptive (location y) → x=y := two_steps
example : works 0 10 := (no_early 0 10 (by decide)).mpr ⟨rfl,rfl⟩
example : ¬works 0 9 := by rw [show works 0 9 ↔ _ from no_early 0 9 (by decide)];decide
example : location 1%8=location 3%8 := tied.1
example : location 1%16≠location 3%16 := tied.2
example : location 0=68719476769 := by decide +kernel
example : location 2=32599907459 := by decide +kernel
example : fiveWords 0%2^36=fiveWords 4%2^36 := extra_depth.1
example : fiveWords 0%2^37≠fiveWords 4%2^37 := extra_depth.2
example : dynamic 33=((1,0),true) := by decide +kernel
example : fixedThree 33=(1,0,0) := by decide +kernel
example : fixedThree (location 0)=(1,0,1) := by decide +kernel
example : stamp 2 2 2 := by decide +kernel
example : stamp 10 2 2 := by decide +kernel
example : stamp 3 6033 3 := by decide +kernel
example : n∈rows → n=33 ∨ n%16=1 ∨ n%16=2 ∨ n%16=3 ∨ n%16=10 :=
  fun h => (member.mp h).imp_right Later.endings
example : oddMod 10=495 := by decide +kernel
example : 2^(2*5693)%6467249=2263410 := by decide +kernel
example : ∀ e n, Long 2 5693 e → ways n 16 ≠ 2^(2*5693^e) := fun _ _ => omit2_5693 _ _
example : ∀ e n, Long 3 89 e → ways n 16 ≠ 2^(3*89^e) := fun _ _ => omit3_89 _ _
LEAN
lean -j1 -s65536 -DwarningAsError=true Good.lean
echo "PASS 37 examples"
cat > Low.lean <<'LEAN'
import CofactorAudit
open Window.Cofactor Window.Warning Window.K Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 400000
example : location 0%16=0 := by decide +kernel
LEAN
cat > Tied.lean <<'LEAN'
import CofactorAudit
open Window.Cofactor Window.Warning Window.K Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 400000
example : location 1%8≠location 3%8 := by decide +kernel
LEAN
cat > Back.lean <<'LEAN'
import CofactorAudit
open Window.Cofactor Window.Warning Window.K Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 400000
example : location 1%16=location 3%16 := by decide +kernel
LEAN
cat > ThirtySix.lean <<'LEAN'
import CofactorAudit
open Window.Cofactor Window.Warning Window.K Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 400000
example : fiveWords 0%2^36≠fiveWords 4%2^36 := by decide +kernel
LEAN
cat > ThirtySeven.lean <<'LEAN'
import CofactorAudit
open Window.Cofactor Window.Warning Window.K Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 400000
example : fiveWords 0%2^37=fiveWords 4%2^37 := by decide +kernel
LEAN
cat > Again.lean <<'LEAN'
import CofactorAudit
open Window.Cofactor Window.Warning Window.K Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 400000
example : adaptive (location 0)=adaptive (location 2) := by decide +kernel
LEAN
cat > High.lean <<'LEAN'
import CofactorAudit
open Window.Cofactor Window.Warning Window.K Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 400000
example : rigid (location 1) 0 10=rigid (location 3) 0 10 := by decide +kernel
LEAN
cat > Clear.lean <<'LEAN'
import CofactorAudit
open Window.Cofactor Window.Warning Window.K Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 400000
example : (along 7 2).2=8 := by decide +kernel
LEAN
cat > Sale.lean <<'LEAN'
import CofactorAudit
open Window.Cofactor Window.Warning Window.K Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 400000
example : oddMod 12=45 := by decide +kernel
LEAN
cat > Factor.lean <<'LEAN'
import CofactorAudit
open Window.Cofactor Window.Warning Window.K Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 400000
example : (2:ℕ)^(2*5693)%6467249=2263411 := by decide +kernel
LEAN
cat > Damage.lean <<'LEAN'
import CofactorAudit
open Window.Cofactor Window.Warning Window.K Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 400000
example : Window.Signs.verifies 6467249 16 2263411 reject6467249_2263410=true := by decide +kernel
LEAN
cat > Digit.lean <<'LEAN'
import CofactorAudit
open Window.Cofactor Window.Warning Window.K Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 400000
example : Window.Signs.verifies 37 16 36 (reject37_36.1,1::reject37_36.2.1,reject37_36.2.2)=true := by decide +kernel
LEAN
for n in Low Tied Back ThirtySix ThirtySeven Again High Clear Sale Factor Damage Digit;do
  if lean -s65536 -j1 -DwarningAsError=true "$n.lean" > "$n.log" 2>&1;then echo "Unexpected acceptance $n";exit 1;fi
  grep -q 'decide.*proved that the proposition' "$n.log" || { head -c 600 "$n.log";exit 1; }
  echo "Rejected $n";head -c 230 "$n.log";echo
done
