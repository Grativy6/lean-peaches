#!/usr/bin/env bash
set -euo pipefail
: "${TESTDIR:?fresh directory with compiled modules on LEAN_PATH}"
cd "$TESTDIR"
set -C
cat > Good.lean <<'LEAN'
import PeakAudit
open Window.FactorGap Window.K Window.Warning
set_option maxRecDepth 8000
set_option exponentiation.threshold 1024
example : Extra 1 0 := (zero_iff _).mpr (by decide)
example : Extra 3 1 := halfway 1
example : Extra 7 1 := (one_iff _).mpr ⟨3,by decide,by decide⟩
example : Extra 7 3 := halfway 3
example : Extra 23 3 := by rw [power_iff];exact ⟨by decide,11,by rw [←show (along 23 3).2=ways 23 3 by rw [along_exact]];decide +kernel⟩
example : Extra 90 2 := by rw [power_iff];exact ⟨by decide,12,by rw [←show (along 90 2).2=ways 90 2 by rw [along_exact]];decide +kernel⟩
example : Extra 33 16 := halfway 16
example : ¬Extra 16 16 := by rw [all_rows _ _ (by decide) (by decide +kernel)];decide
example : boundary 16=51 := by decide +kernel
example : boundary (2^48)=2^50 := by decide +kernel
example : boundary (2^279)=2^550 := by decide +kernel
example : Extra (2^550) (2^279) ↔ (2:ℕ)^550=2^280+1 := very_large_example _ le_rfl
example : Extra (2^511) (2^260) ↔ (2:ℕ)^511=2*2^260+1 := long_rows _ _ (by decide) le_rfl (by decide)
example : ¬Extra (2^50) (2^48) := by rw [all_rows _ _ (by decide) (by decide +kernel)];decide
example : ¬Extra 1090 16 := eleven_zeros.2.2
example : 2^11∣ways 1090 16 := eleven_zeros.1
example : ¬Extra (121+323*(2^120)) 7 := every_323 _ _ le_rfl (by decide)
example : agree 36 := agreement_is_not_a_hit.1
example : ¬Extra 36 16 := agreement_is_not_a_hit.2
example : reject 33=0 := by decide
example : reject 1090=1 := by decide
example : Lift.Trace 16 17 2097185=Lift.Trace 16 17 33 := at_seventeen.1
example : ¬ Extra 351843720888353 16 := at_forty_two.2.2
example : ∃ n, 2^550≤n ∧ Lift.Trace 16 42 n=Lift.Trace 16 42 33 ∧ reject n=1 ∧ ¬Extra n 16 := corner 41 _
example : (∑ i ∈ Finset.range 323,reject (33+2^46*i))=160 := low_bits 33 46
example : CanRead 17 323 := (need_323 16 323).mpr le_rfl
example : ¬CanRead 17 322 := by rw [need_323 16 322];decide
example : CanRead 42 (2^9) := (nine_private 41 9).mpr le_rfl
example : ¬CanRead 42 (2^8) := by rw [nine_private 41 8];decide
example : ¬(∀ j : ℕ, reject (33+2^21*(j+19))=reject (33+2^21*j)) := by
  rw [stride_period _ _ _ ((by decide : Nat.Coprime 323 2).pow_right _)];decide
example : champion.divisors.card=40320 := forty_thousand.2
example : ∀ m : ℕ, m.divisors.card^5≤29^5*m := (best_integer 29).mpr le_rfl
example : 30^20*2^29<(29:ℕ)^20*2^30 := twenty_nine 30 (by decide)
example : ∀ L : ℕ, 2*L^20≤11^20*2^L := (best_log_integer 11).mpr le_rfl
LEAN
lean -j1 -s65536 -DwarningAsError=true Good.lean
echo "PASS 34 examples"
for n in Early Cut Switch Zero Over Single Bits Ones BadTrace FalsePower Divisor Log;do
  cat > "$n.lean" <<'LEAN'
import PeakAudit
open Window.FactorGap Window.K Window.Warning
set_option maxRecDepth 8000
set_option exponentiation.threshold 1024
LEAN
done
echo 'example : boundary 16=52 := by decide +kernel' >> Early.lean
echo 'example : boundary (2^48)=2^49 := by decide +kernel' >> Cut.lean
echo 'example : boundary (2^279)=2^512 := by decide +kernel' >> Switch.lean
echo 'example : reject 1090=0 := by decide' >> Zero.lean
echo 'example : reject 36=1 := by decide' >> Over.lean
echo 'example : CanRead 17 322 := by rw [need_323 16 322];decide' >> Single.lean
echo 'example : CanRead 42 (2^8) := by rw [nine_private 41 8];decide' >> Bits.lean
echo 'example : (∑ i ∈ Finset.range 323,reject (33+2^21*i))=161 := by rw [low_bits];decide' >> Ones.lean
echo 'example : reject 2097185=0 := by decide' >> BadTrace.lean
echo 'example : 2^7 ≡ 2^2 [MOD 17] := by rw [clock17];decide' >> FalsePower.lean
echo 'example : ∀ m : ℕ, m.divisors.card^5≤28^5*m := by rw [best_integer];decide' >> Divisor.lean
echo 'example : ∀ L : ℕ, 2*L^20≤10^20*2^L := by rw [best_log_integer];decide' >> Log.lean
for n in Early Cut Switch Zero Over Single Bits Ones BadTrace FalsePower Divisor Log;do
  if lean -s65536 -j1 -DwarningAsError=true "$n.lean" > "$n.log" 2>&1;then echo "Unexpected acceptance $n";exit 1;fi
  grep -q 'decide.*proved that the proposition' "$n.log" || { head -c 445 "$n.log";exit 1; }
  echo "Rejected $n";head -c 155 "$n.log";echo
done
