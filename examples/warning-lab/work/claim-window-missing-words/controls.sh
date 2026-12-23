#!/usr/bin/env bash
set -euo pipefail
: "${TESTDIR:?fresh TESTDIR and compiled modules on LEAN_PATH}"
cd "$TESTDIR"
set -C
cat > Good.lean <<'LEAN'
import SixBits
open Window.Missing Window.Address Window.Warning Window.K
set_option maxHeartbeats 30000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 8192
example : Faithful 7 5 12 0 := (exact14 _ _ _).mpr (by decide)
example : Faithful 23 9 11 999 := (exact46 _ _ _).mpr (by decide)
example : ¬Faithful 7 4 11 0 := mt (exact14 _ _ _).mp (by decide)
example : ¬Faithful 23 7 10 0 := mt (exact46 _ _ _).mp (by decide)
example : (words 23 7 10 0).card=44 := (all46 _ _ _).mpr (by omega)
example : Faithful 23 13 16 0 := (exact46 _ _ _).mpr (by decide)
example : ¬Faithful 23 14 16 0 := mt (exact46 _ _ _).mp (by decide)
example : (words 7 4 3 0).card=12 := (all14 _ _ _).mpr (by omega)
example : Capacity 93 5000 6 := (bits_iff _ _ _ le_rfl).mpr le_rfl
example : ¬Capacity 93 5000 5 := mt (bits_iff _ _ _ le_rfl).mp (by decide)
example : (along 93 46).2=2^92 := by decide +kernel
example : send 93=0 := by decide +kernel
example : (along 1237940039285380274899124317 46).2.log2=3948 ∧
    2^94 ∣ (along 1237940039285380274899124317 46).2 ∧
    ¬2^95 ∣ (along 1237940039285380274899124317 46).2 := by decide +kernel
example : word9 1237940039285380274899124317=101 ∧
    testBit90 1237940039285380274899124317=false ∧
    seen 23 (Window.Scale.free 23) 90 1237940039285380274899124317=531115763433445331238137445 :=
    by decide +kernel
example : send 1237940039285380274899124317=36 := by decide +kernel
example : (along 134217757 14).2.log2=341 ∧ 2^29 ∣ (along 134217757 14).2 ∧
    ¬2^30 ∣ (along 134217757 14).2 := by decide +kernel
example : seen 7 (Window.Scale.free 7) 27 134217757=33243526 ∧
    seen 7 (Window.Scale.free 7) 28 134217757=167461254 := by decide +kernel
example : 10∈support 14 7 11 9999 := (exact_ten14 _ _).mpr le_rfl
example : 10∉support 46 7 11 0 := mt (exact_ten46 _ _).mp (by decide)
LEAN
lean -j1 -DwarningAsError=true Good.lean
echo "PASS 19 controls"
for n in Short Late OneExtra Width Earlier WrongBit Charge Ghost;do
  printf 'import SixBits\nopen Window.Missing Window.Address Window.Warning\n' > "$n.lean"
done
echo 'example : Faithful 23 7 10 0 := by rw [exact46];decide' >> Short.lean
echo 'example : Faithful 7 5 11 4000 := by rw [exact14];decide' >> Late.lean
echo 'example : Faithful 23 14 16 0 := by rw [exact46];decide' >> OneExtra.lean
echo 'example : Capacity 93 0 5 := by rw [bits_iff _ _ _ le_rfl];decide' >> Width.lean
echo 'example : CanTell 90 93 10000 := by rw [tell_iff _ _ _ le_rfl];decide' >> Earlier.lean
echo 'example : testBit90 93=false := by rw [displayed.2.1];decide' >> WrongBit.lean
echo 'example : word9 93=100 := by rw [displayed.1];decide' >> Charge.lean
echo 'example : 10∈support 14 7 12 0 := by rw [exact_ten14];decide' >> Ghost.lean
for n in Short Late OneExtra Width Earlier WrongBit Charge Ghost; do
  if lean -j1 -DwarningAsError=true "$n.lean" > "$n.log" 2>&1;then echo "Unexpected acceptance $n";exit 1;fi
  grep -q 'decide.*proved that the proposition' "$n.log" || { head -c 610 "$n.log";exit 1; }
  echo "Rejected $n";head -c 152 "$n.log";echo
done
