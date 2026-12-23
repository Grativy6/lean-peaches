#!/usr/bin/env bash
set -euo pipefail
: "${TESTDIR:?fresh directory with the compiled modules on LEAN_PATH}"
cd "$TESTDIR"
set -C
cat > Good.lean <<'LEAN'
import ScreenAudit
open Window.Nineteen Window.Growing Window.PrimeBand
set_option maxRecDepth 10000
set_option exponentiation.threshold 2000
example : check 17 0=true := by decide +kernel
example : check 17 1=false := by decide +kernel
example : check 23 1=true := by decide +kernel
example : check 23 2=false := by decide +kernel
example : check 689 2=true := by decide +kernel
example : check 689 3=false := by decide +kernel
example : check 347 4=false := by decide +kernel
example : check 45833 5=true := by decide +kernel
example : check 45833 6=false := by decide +kernel
example : check 1031 243=true := by decide +kernel
example : check 32 5=true := by decide +kernel
example : stop 1031=none := permanent
example : stop 347=some 4 := by decide +kernel
example : stop 5=none := by decide +kernel
example : corner 2=corner 3 := three_returns.2.2.1.trans three_returns.2.2.2.1.symm
example : next 17=17 := marks.2.1
example : accepts true 1 3 := by decide
example : ¬ accepts false 7 3 := by decide
example : accepts false 7 7 := by decide
example : tally 19 (fun i => Pass 1 (child 0 i))=10 := (children 0).trans (by decide)
example : tally 19 (fun i => Pass 2 (child 1 i))=1 := (children 1).trans (by decide)
example : loss 5 342=37 := by rw [show 342=due 1 by decide,starting_here (by rw [slot,three_returns.1])];decide +kernel
example : loss 347 342=38 := by rw [show 342=due 1 by decide,starting_here (by rw [slot,three_returns.1];decide)];decide +kernel
example : west.row 0=214 ∧ east.row 0=290 := starts_apart
example : matchesAt 0 214 := by rw [one_more,starts_apart.1];exact .inl (Nat.ModEq.refl _)
example : matchesAt 0 290 := by rw [one_more,starts_apart.2];exact .inr (Nat.ModEq.refl _)
example : tally (19^(40+3)) (matchesAt 40)=38 := thirty_eight 40
example : ¬ ∃ n, Seen 19 1031 n := two_tests.2.1
example : ¬ ∃ n, Window.K.ways n 16=2^1031 := two_tests.2.2
LEAN
lean -s65536 -j1 -DwarningAsError=true Good.lean
echo "PASS 29 controls"
for n in Zero All Skip Keep Early Late FalseStop Flip Allow Erase Wrong Exchange Both Changed;do
  cat > "$n.lean" <<'LEAN'
import ScreenAudit
open Window.Nineteen Window.Growing Window.PrimeBand
set_option maxRecDepth 10000
set_option exponentiation.threshold 2000
LEAN
done
echo 'example : check 17 0=false := by decide +kernel' >> Zero.lean
echo 'example : check 17 1=true := by decide +kernel' >> All.lean
echo 'example : check 23 2=true := by decide +kernel' >> Skip.lean
echo 'example : check 347 4=true := by decide +kernel' >> Keep.lean
echo 'example : check 45833 5=false := by decide +kernel' >> Early.lean
echo 'example : check 45833 6=true := by decide +kernel' >> Late.lean
echo 'example : check 1031 243=false := by decide +kernel' >> FalseStop.lean
echo 'example : accepts true 1 2 := by decide +kernel' >> Flip.lean
echo 'example : accepts false 7 8 := by decide +kernel' >> Allow.lean
echo 'example : ¬accepts false 7 7 := by decide +kernel' >> Erase.lean
echo 'example : west.row 0=290 := by decide +kernel' >> Wrong.lean
echo 'example : east.row 0=214 := by decide +kernel' >> Exchange.lean
echo 'example : rightWord 1031%19=7 := by rw [reads_1031.2.1];decide' >> Both.lean
echo 'example : Q (left 5)%31=0 := by decide +kernel' >> Changed.lean
for n in Zero All Skip Keep Early Late FalseStop Flip Allow Erase Wrong Exchange Both Changed;do
  if lean -j1 -DwarningAsError=true "$n.lean" > "$n.log" 2>&1;then echo "Unexpected acceptance $n";exit 1;fi
  grep -q 'decide.*proved that the proposition' "$n.log" || { head -c 445 "$n.log";exit 1; }
  echo "Rejected $n";head -c 155 "$n.log";echo
done
