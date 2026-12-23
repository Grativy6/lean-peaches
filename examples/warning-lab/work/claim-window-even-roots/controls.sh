#!/usr/bin/env bash
set -eu
: "${TESTDIR:?fresh scratch path and compiled modules on LEAN_PATH}"
cd "$TESTDIR"
set -C
cat > Good.lean <<'LEAN'
import FalseBell
open Window.EvenRoot Window.Warning Window.Turn Window.K
example : signBit 1=false := two_setup.1
example : Perfect 1 1 := ⟨16,rfl⟩
example : patch 1 1 0 137 := all_zero_patch _ _
example : Extra 90 2 := (two_iff _).mpr (.inr rfl)
example : Extra 23 3 := (three_iff _).mpr (.inr rfl)
example : Extra 37 18 := (lengths _ _ (.inl rfl) (by decide)).mpr rfl
example : Extra 41 20 := (lengths _ _ (.inr rfl) (by decide)).mpr rfl
example : ¬Extra 42 20 := mt (lengths _ _ (.inr rfl) (by decide)).mp (by decide)
example : patch 10 0 startAt 32 := recovered.1
example : ¬patch 10 0 startAt 33 := recovered.2
example : flags false 8 0 3=1 := by decide +kernel
example : flags false 7 0 3=0 := by decide +kernel
example : flags true 64 (2^64-1) 6=1 := by decide +kernel
example : flags true 64 (2^63-1) 6=0 := by decide +kernel
LEAN
lean -j1 -DwarningAsError=true Good.lean
echo 'PASS fourteen controls'
for n in WrongSide TooEarly FalseRow Missed Overflow Fake Saturated Offset;do
  printf 'import FalseBell\nopen Window.EvenRoot Window.Warning Window.Turn Window.K\n' > "$n.lean"
done
echo 'example : signBit 9=false := by rw [sign18];decide' >> WrongSide.lean
echo 'set_option maxHeartbeats 10000000 in example : Window.EvenRoot.size 10 64+20≤2^200 := by decide +kernel' >> TooEarly.lean
echo 'example : Extra 42 20 := by rw [lengths _ _ (.inr rfl) (by decide)];decide' >> FalseRow.lean
echo 'example : ¬Extra 37 18 := by rw [lengths _ _ (.inl rfl) (by decide)];decide' >> Missed.lean
echo 'example : flags false 7 0 3=1 := by decide' >> Overflow.lean
echo 'example : flags true 64 (2^63-1) 6=1 := by decide' >> Fake.lean
echo 'example : Extra 20 20 := by rw [lengths _ _ (.inr rfl) (by decide)];decide' >> Saturated.lean
echo 'example : patch 10 0 187695770 32 := by rw [lost _ (by decide)];decide' >> Offset.lean
for n in WrongSide TooEarly FalseRow Missed Overflow Fake Saturated Offset;do
  if lean -j1 -DwarningAsError=true "$n.lean" > "$n.log" 2>&1;then echo "Unexpected acceptance $n";exit 1;fi
  grep -q 'decide.*proved that the proposition' "$n.log" || { head -c 570 "$n.log";exit 1; }
  echo "Rejected $n";head -c 140 "$n.log";echo
done
