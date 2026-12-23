#!/usr/bin/env bash
set -euo pipefail
: "${TESTDIR:?fresh directory with compiled modules on LEAN_PATH}"
cd "$TESTDIR"
set -C
cat > Good.lean <<'LEAN'
import LinksAudit
open Window.Cofactor Window.K Window.Warning Window.Signs Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
example : 14688 = 17*32*27 := by decide
example : ∀ b, ways 33 16=2^b → (17∣b ↔ 14688∣b) := fun _ h => equivalence h
example : ¬(17∣32) := by decide
example : ∀ n e : ℕ, (∑ j∈range 17, n.choose j) ≠ 2^(17*23^e) := fun n e => missing17 (p:=23) (by decide) n e
example : ∀ n e : ℕ, (∑ j∈range 17, n.choose j) ≠ 2^(17*17^e) := fun n e => missing17 (p:=17) (by decide) n e
example : 17∣(17*2^5) ∧ ¬14688∣(17*2^5) := by decide
example : 17∣(17*3^3) ∧ ¬14688∣(17*3^3) := by decide
example : (along 17 16).2+1=2^17 := by decide +kernel
example : 2^17%953=511 := by decide
example : 2^34%953=952 := by decide
example : 2^51%953=442 := by decide
example : 2^14688%5441=1 := by decide +kernel
example : 2^14688%953=1 ∧ 2^14688%103=1 ∧ 2^14688%613=1 ∧
    2^14688%3673=1 ∧ 2^14688%38737=1 := by decide +kernel
LEAN
lean -j1 -s65536 -DwarningAsError=true Good.lean
echo "PASS 13 examples"
cat > Step.lean <<'LEAN'
import LinksAudit
open Window.Cofactor Window.K Window.Warning Window.Signs Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
example : 68∣17 := by decide +kernel
LEAN
cat > Last.lean <<'LEAN'
import LinksAudit
open Window.Cofactor Window.K Window.Warning Window.Signs Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
example : 14688∣7344 := by decide +kernel
LEAN
cat > Miss.lean <<'LEAN'
import LinksAudit
open Window.Cofactor Window.K Window.Warning Window.Signs Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
example : 2^1836%38737=1 := by decide +kernel
LEAN
cat > OneShort.lean <<'LEAN'
import LinksAudit
open Window.Cofactor Window.K Window.Warning Window.Signs Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
example : (along 17 16).2=2^17 := by decide +kernel
LEAN
cat > Mutation.lean <<'LEAN'
import LinksAudit
open Window.Cofactor Window.K Window.Warning Window.Signs Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
example : verifies 5441 16 2988 reject5441_2989=true := by decide +kernel
LEAN
for n in Step Last Miss OneShort Mutation;do
  if lean -s65536 -j1 -DwarningAsError=true "$n.lean" > "$n.log" 2>&1;then echo "Unexpected acceptance $n";exit 1;fi
  grep -q 'decide.*proved that the proposition' "$n.log" || { head -c 600 "$n.log";exit 1; }
  echo "Rejected $n";head -c 230 "$n.log";echo
done
