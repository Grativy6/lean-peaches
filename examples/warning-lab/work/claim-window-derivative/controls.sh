#!/usr/bin/env bash
set -euo pipefail
: "${TESTDIR:?fresh TESTDIR and compiled modules on LEAN_PATH}"
cd "$TESTDIR"
set -C
cat > Good.lean <<'LEAN'
import DyadicWindow
open Window.Derivative Window.Missing
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
example : safeTest 1 0=true := by decide +kernel
example : safeTest 2 0=true := by decide +kernel
example : safeTest 3 0=false := by decide +kernel
example : safeTest 3 3=true := by decide +kernel
example : safeTest 4 1=true := by decide +kernel
example : safeTest 4 0=false := by decide +kernel
example : measuredExact 4 1 1 1=4 := by decide +kernel
example : measuredExact 3 3 6 0=1 := by decide +kernel
example : checkWindow 4 1 3 1=true := by decide +kernel
example : checkWindow 4 1 4 1=false := by decide +kernel
example : checkWindow 4 1 1 8=false := by decide +kernel
example : (jet 7 3).2.1=384 := by decide +kernel
example : priceIs 46 42=0 := by rw [←fee46,center46]
example : priceIs 14 11=1 := by rw [←fee14,center14]
example : (support (2^10) 18 8 100000).card=1024 := by rw [two_counts 10];decide
example : (support (2^10) 19 8 100000).card=2048 := by rw [two_counts 10];decide
example : (support (2^0) 28 17 179).card=2048 := by rw [two_counts 0];decide
example : 2*labelsAt 46 72 71+labelsAt 46 72 73=3*labelsAt 46 72 72 := by
  have h := three46 (d:=72) (by decide)
  rw [show 72-1=71 by rfl,show 72+1=73 by rfl] at h
  exact h
example : 2*labelsAt 14 72 71+labelsAt 14 72 73=3*labelsAt 14 72 72+1 := by
  have h := three14 (d:=72) (by decide)
  rw [show 72-1=71 by rfl,show 72+1=73 by rfl] at h
  exact h
example : checkWindow 1 0 0 0=true := by decide +kernel
LEAN
lean -j1 -DwarningAsError=true Good.lean
echo "PASS 20 controls"
for n in Gap Extra Cutoff Overpay Shallow Short WrongPrice Early;do
  printf 'import DyadicWindow\nopen Window.Derivative Window.Missing\n' > "$n.lean"
done
echo 'example : priceIs 46 42=1 := by rw [←fee46,center46];decide' >> Gap.lean
echo 'example : priceIs 14 11=0 := by rw [←fee14,center14];decide' >> Extra.lean
echo 'example : (support (2^10) 19 8 100000).card=1024 := by rw [two_counts 10];decide' >> Cutoff.lean
echo 'example : need (2^10) 18=9 := by rw [two_need 10];decide' >> Overpay.lean
echo 'example : safeTest 4 0=true := by decide' >> Shallow.lean
echo 'example : checkWindow 4 1 1 8=true := by rw [show checkWindow 4 1 1 8=false by decide +kernel];decide' >> Short.lean
echo 'example : measuredExact 4 1 1 1=3 := by rw [show measuredExact 4 1 1 1=4 by decide +kernel];decide' >> WrongPrice.lean
echo 'example : peak 46=44 := by rw [peak46];decide' >> Early.lean
for n in Gap Extra Cutoff Overpay Shallow Short WrongPrice Early;do
  if lean -j1 -DwarningAsError=true "$n.lean" > "$n.log" 2>&1;then echo "Unexpected acceptance $n";exit 1;fi
  grep -q 'decide.*proved that the proposition' "$n.log" || { head -c 610 "$n.log";exit 1; }
  echo "Rejected $n";head -c 152 "$n.log";echo
done
