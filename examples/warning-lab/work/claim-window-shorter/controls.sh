#!/usr/bin/env bash
set -euo pipefail
: "${TESTDIR:?use a fresh folder with the compiled modules on LEAN_PATH}"
cd "$TESTDIR"
set -C
cat > Good.lean <<'LEAN'
import SmallEcho
open Window.Shorter Window.Samples Window.Warning
set_option exponentiation.threshold 32770
set_option maxRecDepth 5000
example : start 16=5168 := by decide +kernel
example : start 24=7728 := by decide +kernel
example : start 64=26684 := by decide +kernel
example : start 46=16982 := by decide +kernel
example : start 1024=622676 := by decide +kernel
example : Window.Roots.bound 1024=81823746 := by decide +kernel
example : ceiling 46=45 := by decide +kernel
example : ceiling 22=23 := by decide +kernel
example : ceiling 63=1 := by decide +kernel
example : ceiling 64=65 := by decide +kernel
example : start 8192>47*8192*(13+3) := by decide +kernel
example : gate 24 17 524305=true := by decide +kernel
example : gate 24 19 524305=true := by decide +kernel
example : gate 24 13 524305=false := by decide +kernel
example : gate 24 7 524305=true := by decide +kernel
example : gate 24 13 49=true := by decide +kernel
example : gate 24 17 49=true := by decide +kernel
example : gate 24 19 49=true := by decide +kernel
example : request 16 (2^5168)=80104 := by decide +kernel
example : ¬Extra 524305 24 := caught.2.2.2
example : Extra 49 24 := halfway 24
example : ¬Extra 50 24 := mt (prefix_all (by decide : 16≤24) (by decide) (by decide : 50<2^32770)).mp (by decide)
example : (exactRows 46).ncard≤45 := (all_rows (by decide : 16≤46) (by decide)).2.2
example : (exactRows 64).ncard≤65 := sixty_four
LEAN
lean -j1 -DwarningAsError=true Good.lean
echo "PASS 24 controls"
for n in First Budget Shallow AllSlots Swap Extra Seven RejectCenter TrueRow;do
  printf 'import SmallEcho\nopen Window.Shorter Window.Samples\nset_option exponentiation.threshold 32770\n' > "$n.lean"
done
echo 'example : start 46=16981 := by decide +kernel' >> First.lean
echo 'example : start 8192 ≤ 47*8192*(13+3) := by decide +kernel' >> Budget.lean
echo 'example : request 16 (2^5168) ≤ 80103 := by rw [show request 16 (2^5168) = 80104 by decide +kernel];decide' >> Shallow.lean
echo 'example : ceiling 46=47 := by decide +kernel' >> AllSlots.lean
echo 'example : gate 24 17 524305=false := by rw [show gate 24 17 524305=true by decide +kernel];decide' >> Swap.lean
echo 'example : gate 24 13 524305=true := by rw [show gate 24 13 524305=false by decide +kernel];decide' >> Extra.lean
echo 'example : gate 24 7 524305=false := by rw [show gate 24 7 524305=true by decide +kernel];decide' >> Seven.lean
echo 'example : gate 24 13 49=false := by rw [show gate 24 13 49=true by decide +kernel];decide' >> RejectCenter.lean
echo 'example : smallReading 24 13 524305=4096 := by rw [show smallReading 24 13 524305=5695 by decide +kernel];decide' >> TrueRow.lean
for n in First Budget Shallow AllSlots Swap Extra Seven RejectCenter TrueRow;do
  if lean -j1 -DwarningAsError=true "$n.lean" > "$n.log" 2>&1;then echo "Unexpected acceptance $n";exit 1;fi
  grep -q 'decide.*proved that the proposition' "$n.log" || { head -c 610 "$n.log";exit 1; }
  echo "Rejected $n";head -c 185 "$n.log";echo
done
