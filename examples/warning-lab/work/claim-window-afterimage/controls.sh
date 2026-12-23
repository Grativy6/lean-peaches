#!/usr/bin/env bash
set -euo pipefail
: "${TESTDIR:?fresh directory with compiled modules on LEAN_PATH}"
cd "$TESTDIR"
set -C
cat > Good.lean <<'LEAN'
import ReturnAudit
open Window.Addresses Window.K Window.Spill Window.Warning
set_option maxRecDepth 16000
set_option exponentiation.threshold 2000
set_option maxHeartbeats 9000000
example : (states 14 11 0).card=124 := fork14.1
example : (states 14 12 2048).card=188 := fork14.2.2
example : (states 14 9000 4096).card=60 :=
  (first14 12).mpr le_rfl _ (by decide) _ (dvd_refl _)
example : 2^11∣ways 138 14 := ((last_address14 _ (by decide)).1).mpr (by decide)
example : ¬2^12∣ways 138 14 := (last_address14 _ (by decide)).2
example : addresses tree14=12 := gate14.1
example : (states 29 19 0).card=1332 := fork29.1
example : (states 29 20 524288).card=2356 := fork29.2.2
example : (states 29 9000 1048576).card=308 :=
  (first29 20).mpr le_rfl _ (by decide) _ (dvd_refl _)
example : 2^19∣ways 4114 29 := ((last_address29 _ (by decide)).1).mpr (by decide)
example : ¬2^20∣ways 4114 29 := (last_address29 _ (by decide)).2
example : addresses tree29=27 := gate29.1
example : (states 46 11 0).card=968 := fork46.1
example : (states 46 12 2048).card=712 := fork46.2.2
example : (states 46 9000 4096).card=1224 :=
  (first46 12).mpr le_rfl _ (by decide) _ (dvd_refl _)
example : 2^10∣ways 10 46 := ((last_address46 _ (by decide)).1).mpr (by decide)
example : ¬2^11∣ways 10 46 := (last_address46 _ (by decide)).2
example : addresses tree46=44 := gate46.1
example : (states 27 16 0).card=4836 := fork27.1
example : (states 27 17 65536).card=740 := fork27.2.2
example : (states 27 9000 131072).card=8932 :=
  (first27 17).mpr le_rfl _ (by decide) _ (dvd_refl _)
example : 2^10∣ways 10 27 := ((last_address27 _ (by decide)).1).mpr (by decide)
example : ¬2^11∣ways 10 27 := (last_address27 _ (by decide)).2
example : addresses tree27=25 := gate27.1
example : (states 91 16 0).card=31568 := fork91.1
example : (states 91 17 65536).card=15184 := fork91.2.2
example : (states 91 9000 131072).card=47952 :=
  (first91 17).mpr le_rfl _ (by decide) _ (dvd_refl _)
example : 2^10∣ways 10 91 := ((last_address91 _ (by decide)).1).mpr (by decide)
example : ¬2^11∣ways 10 91 := (last_address91 _ (by decide)).2
example : addresses tree91=89 := gate91.1
example : (states 123 16 0).card=45860 := fork123.1
example : (states 123 17 65536).card=29476 := fork123.2.2
example : (states 123 9000 131072).card=62244 :=
  (first123 17).mpr le_rfl _ (by decide) _ (dvd_refl _)
example : 2^11∣ways 138 123 := ((last_address123 _ (by decide)).1).mpr (by decide)
example : ¬2^12∣ways 138 123 := (last_address123 _ (by decide)).2
example : addresses tree123=121 := gate123.1
example : (slice 14 11 0 138 3).card=64 := by rw [bump14 _ (by decide)];decide
example : (slice 29 19 0 4114 4).card=1024 := by rw [bump29 _ (by decide)];decide
example : Window.Cover.Given 46 92 0 11 := (price46 _ _ (by decide) (dvd_zero _)).1
example : ¬Window.Cover.Given 46 92 0 10 := (price46 _ _ (by decide) (dvd_zero _)).2
example : works question := one_bit
example : works (fun b => !(question b)) := (four_iff
  (f:=fun b => !(question b)) (by intro b;exact congrArg Bool.not (question_repeats b))).mpr (Or.inr rfl)
example : question 9=true ∧ question 11=false := by decide
example : readDepth [32,60,108,176,272,376,488,648,776,968,1096,968] 968 true=9 := by decide
example : readDepth [32,60,108,176,272,376,488,648,776,968,1096,968] 968 false=11 := by decide
example : ¬ works (fun b => decide (b%2=1)) := fun h =>
  (constraints h).2.2.2 (by decide)
LEAN
lean -j1 -s65536 -DwarningAsError=true Good.lean
echo "PASS 46 examples"
for n in Early Flip Away Gone BadRoof BadAddress Pair Half Cost Smaller First FakePeak Parity Repeat;do
  cat > "$n.lean" <<'LEAN'
import ReturnAudit
open Window.Addresses Window.K Window.Spill Window.Warning
set_option maxRecDepth 16000
set_option exponentiation.threshold 2000
set_option maxHeartbeats 9000000
LEAN
done
echo 'example : (states 14 11 0).card=60 := by rw [fork14.1];decide' >> Early.lean
echo 'example : (states 46 11 0).card=1224 := by rw [fork46.1];decide' >> Flip.lean
echo 'example : (states 29 20 524288).card=308 := by rw [fork29.2.2];decide' >> Away.lean
echo 'example : (slice 14 12 0 138 3).card=64 := by rw [bump14 _ (by decide)];decide' >> Gone.lean
echo 'example : Ceiling data14 138 3 16 4 := by decide +kernel' >> BadRoof.lean
echo 'example : 2^11∣ways 10 14 := by rw [(last_address14 _ (by decide)).1];decide' >> BadAddress.lean
echo 'example : addresses tree123=123 := by rw [gate123.1];decide' >> Pair.lean
echo 'example : (states 29 18 0).card=820 := by rw [count29 _ (by decide)];decide' >> Half.lean
echo 'example : Window.Cover.Given 14 12 0 5 := by rw [cost_at verified14 (by decide) _ _ _ (by decide) (dvd_zero _)];decide +kernel' >> Cost.lean
echo 'example : (states 91 17 0).card=31568 := by rw [fork91.2.1];decide' >> Smaller.lean
echo 'example : (∀ u≥16, ∀ z : ℕ, 2^16∣z → (states 27 u z).card=8932) := by rw [first27];decide' >> First.lean
echo 'example : Peak 0 1 0 0 := by decide' >> FakePeak.lean
echo 'example : question 9=question 11 := by decide' >> Parity.lean
echo 'example : seen 46 10=seen 46 12 := by rw [collision46.2.2.1,collision46.2.2.2];decide' >> Repeat.lean
for n in Early Flip Away Gone BadRoof BadAddress Pair Half Cost Smaller First FakePeak Parity Repeat;do
  if lean -s65536 -j1 -DwarningAsError=true "$n.lean" > "$n.log" 2>&1;then echo "Unexpected acceptance $n";exit 1;fi
  grep -q 'decide.*proved that the proposition' "$n.log" || { head -c 445 "$n.log";exit 1; }
  echo "Rejected $n";head -c 155 "$n.log";echo
done
