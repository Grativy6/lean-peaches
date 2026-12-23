#!/usr/bin/env bash
set -euo pipefail
: "${TESTDIR:?fresh directory and compiled modules on LEAN_PATH}"
cd "$TESTDIR"
set -C
cat > Examples.lean <<'LEAN'
import SameWord
open Window.Address
set_option maxHeartbeats 24000000
set_option maxRecDepth 16000
example : out16 32 20=10361884680 := by decide +kernel
example : out16 32 148=32441548810 := by decide +kernel
example : out18 36 184=37 := by decide +kernel
example : out18 36 56=13271672741 := by decide +kernel
example : out20 40 61=215841374221 := by decide +kernel
example : out20 40 125=133743771668 := by decide +kernel
example : seen 10 27 6 13=seen 10 27 6 20 := pair20.1.trans pair20.2.1.symm
example : seen 10 27 7 13≠seen 10 27 7 20 := pair20.2.2
example : Window.Address.Adequate 8 3 30 9 3 := (exact_bits resolves16 _ _).mpr le_rfl
example : ¬Window.Address.Adequate 8 3 30 9 2 := mt (exact_bits resolves16 _ _).mp (by decide)
example : Window.Address.Adequate 9 0 11 0 0 := (exact_bits resolves18 _ _).mpr le_rfl
example : Decides 8 30 32 8 36 100 := (stairs16 (by decide) _ _ _).mpr (by decide)
example : Decides 9 11 36 5 7 100 := (stairs18 (by decide) _ _ _).mpr (by decide)
example : Decides 10 27 40 7 39 100 := (stairs20 (by decide) _ _ _).mpr (by decide)
example : ¬Decides 10 27 40 6 1 50000 := twin20 _ _
example : Packs 8 30 8 32 50000 4 := (price16 (by decide) _ _).mpr (by decide)
example : Packs 9 11 8 36 50000 5 := (price18 (by decide) _ _).mpr (by decide)
example : Packs 10 27 7 40 50000 5 := (price20 (by decide) _ _).mpr (by decide)
LEAN
lean -j1 -DwarningAsError=true Examples.lean
echo 'PASS 18 additional checks, including six running decoders'
for n in Short Weak OneMore Plateau Tiny Repeat Wrong Early;do
  printf 'import SameWord\nopen Window.Address\n' > "$n.lean"
done
echo 'example : Decoder 10 1 27 40 6 1000 := by rw [limits20];decide' >> Short.lean
echo 'example : Decoder 10 1 27 5 70 1000 := by rw [limits20];decide' >> Weak.lean
echo 'example : Decides 8 30 32 8 37 1000 := by rw [stairs16 (by decide)];decide' >> OneMore.lean
echo 'example : Decides 9 11 36 7 8 1000 := by rw [stairs18 (by decide)];decide' >> Plateau.lean
echo 'example : Packs 9 11 8 36 1000 4 := by rw [price18 (by decide)];decide' >> Tiny.lean
echo 'example : Window.Address.Adequate 8 3 30 30 2 := by rw [exact_bits resolves16];decide' >> Repeat.lean
echo 'example : seen 10 27 6 13≠61 := by rw [pair20.1];decide' >> Wrong.lean
echo 'example : Decoder 8 3 30 6 19 0 := by rw [limits16];decide' >> Early.lean
for n in Short Weak OneMore Plateau Tiny Repeat Wrong Early;do
  if lean -j1 -DwarningAsError=true "$n.lean" > "$n.log" 2>&1;then echo "Unexpected pass $n";exit 1;fi
  grep -q 'decide.*proved that the proposition' "$n.log" || { head -c 650 "$n.log";exit 1; }
  echo "Rejected $n";head -c 140 "$n.log";echo
done
