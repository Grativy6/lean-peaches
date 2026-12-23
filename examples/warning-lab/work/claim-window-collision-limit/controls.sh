#!/usr/bin/env bash
set -euo pipefail
: "${TESTDIR:?fresh directory with the compiled modules on LEAN_PATH}"
cd "$TESTDIR"
set -C
cat > Good.lean <<'LEAN'
import AskTheRow
open Window.FixedPair Window.PrimeBand Window.Warning DrawBatches TheSameDraw
example : Same 17 1 9 := by decide +kernel
example : ¬Same (17^2) 1 9 := by decide +kernel
example : Same (17^2) 52 43 := by decide +kernel
example : ¬Same (29^1) 1 9 := by rw [exact29];decide
example : recover (atRow count16 1) (atRow fit16 1)=1 := on_row _
example : recover (atRow count16 9) (atRow fit16 9)=9 := on_row _
example : forExponent 91=0 := wrong_address.1
example : 17∣shared (left 91) (rightWord 91) := compare91.2.2.1
example : forExponent 17=1 := at_seventeen
example : forExponent 72761=2 := twice.1
example : Extra 33 16 ∧ bill 32≠0 := ⟨honest_control.1,center_control⟩
example : checksRow 100 42 60 (fun j => j=59 ∨ j=60) := by rw [sixty_test];decide
example : votes [60,42,42,59] 60=3 := by decide
example : play 100 (pick 60) 0 [10,9]=60 := by decide
example : play 100 (pick 0) 0 [100]=0 := by decide
example : play 100 (pick 100) 0 [1,1,1,1,1,1,1]=100 := by decide
example : capacity (spread 6 7)=96 := by decide
example : solvesRows 100 [1,1,1,1,1,1,1] (pool 100 1000000) := by rw [row_schedules];decide
example : budget 100 2 19 := by rw [optimal_iff _ _ _ (by decide)];decide
example : Universal 0 [] := by rw [capacity_iff];decide
LEAN
lean -j1 -DwarningAsError=true Good.lean
echo "PASS 20 controls"
for n in Merge Lose ForgetGuard Hold Only59 Only60 Short Batch AllAtOnce FalseReply;do
  cat > "$n.lean" <<'LEAN'
import AskTheRow
open Window.FixedPair Window.PrimeBand Window.Warning DrawBatches TheSameDraw
LEAN
done
echo 'example : Same (17^2) 1 9 := by decide +kernel' >> Merge.lean
echo 'example : ¬Same (17^2) 52 43 := by decide +kernel' >> Lose.lean
echo 'example : forExponent 91≥1 := by rw [wrong_address.1];decide' >> ForgetGuard.lean
echo 'example : forExponent 72761≥3 := by rw [twice.1];decide' >> Hold.lean
echo 'example : checksRow 100 42 60 (fun j => j=59) := by rw [sixty_test];decide' >> Only59.lean
echo 'example : checksRow 100 42 60 (fun j => j=60) := by rw [sixty_test];decide' >> Only60.lean
echo 'example : budget 100 2 18 := by rw [optimal_iff _ _ _ (by decide)];decide' >> Short.lean
echo 'example : budget 100 6 7 := by rw [optimal_iff _ _ _ (by decide)];decide' >> Batch.lean
echo 'example : solvesRows 100 [99] (pool 100 0) := by rw [row_schedules];decide' >> AllAtOnce.lean
echo 'example : play 100 (pick 60) 0 [10,9]=61 := by decide' >> FalseReply.lean
for n in Merge Lose ForgetGuard Hold Only59 Only60 Short Batch AllAtOnce FalseReply;do
  if lean -j1 -DwarningAsError=true "$n.lean" > "$n.log" 2>&1;then echo "Unexpected acceptance $n";exit 1;fi
  grep -q 'decide.*proved that the proposition' "$n.log" || { head -c 445 "$n.log";exit 1; }
  echo "Rejected $n";head -c 155 "$n.log";echo
done
