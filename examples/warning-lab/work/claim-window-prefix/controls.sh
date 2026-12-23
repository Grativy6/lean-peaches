#!/usr/bin/env bash
set -euo pipefail
: "${TESTDIR:?new directory with compiled modules on LEAN_PATH}"
cd "$TESTDIR"
set -C
cat > Good.lean <<'LEAN'
import ShowAudit
open Window.Prefix Window.Exponents Window.K Window.Warning Window.Growing Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 32768
example : Extra 33 16 := halfway 16
example : ¬Extra 16 16 := by rw [power_iff]; omega
example : 97*base96=M97 := by decide +kernel
example : M97=ceiling := by decide
example : M107=Nat.lcmUpto 108 := by decide +kernel
example : M107=1113121*M97 := by decide +kernel
example : ¬Forces 12610 M97 := short97
example : Forces 12611 M101 := full101
example : From 11717 M97 M101 := conditional101.mpr le_rfl
example : ¬From 11716 M97 M101 := by rw [conditional101];decide
example : ¬Forces 11717 M101 := by rw [at_price101];decide
example : ¬Forces 15450 M103 := short103
example : Forces 15451 M103 := full103
example : ¬Forces 17976 M107 := short107
example : Forces 17977 M107 := full107
example : nineteen 12610 M97 gap97 := list97
example : nineteen 12610 M101 shared := list101
example : nineteen 15450 M103 gap103 := list103
example : nineteen 17976 M107 gap107 := list107
example : shared%M97=gap97 := by decide
example : shared / M97=14 := by decide
example : shared ≠ gap101 := by decide
example : gap107%M103=15 ∧ gap107/M103=56 := by decide +kernel
example : 2^(gap107%card17977.d)%17977=2435 := by decide +kernel
example : ink17977.testBit 2435=false := by decide +kernel
example : 2^(gap103%card15451.d)%15451=9184 := by decide +kernel
example : (family107.tail).length=18 := by decide +kernel
example : (bank 82 16)=107147677900122307955347471 := by decide +kernel
example : charge 16 (bank 82 16)=96 := by decide +kernel
example : Fits 82 16 picked 4200 := same_primes
example : feasible 82 16 4200 := at4200.mpr (by decide)
example : ¬feasible 83 16 4200 := by rw [at4200];decide
example : Imitates 82 16 4200 166 := all_splits
example : ¬Imitates 83 16 4200 166 := by rw [price4200];decide
example : face (Window.Prefix.countAt picked) 83 := by unfold face;decide +kernel
example : ¬face (Window.Prefix.countAt picked) 75 := by unfold face;decide +kernel
example : ¬face (Window.Prefix.countAt picked) 85 := by unfold face;decide +kernel
example : Speed 17976 16 M107 gap107 1 16 := nineteen_with_length.mpr (.inr rfl)
example : ¬Speed 17977 16 M107 gap107 1 16 := by rw [eighteen_with_length]; unfold original;decide
example : Speed 17977 16 M107 32 1 16 := eighteen_with_length.mpr (.inr rfl)
example : ¬Speed 17976 16 M107 32 1 15 := too_fast (by decide) (by decide) (by decide)
example : cap 16 15=240 := by decide +kernel
example : (floorAt 16 1 0, floorAt 16 15 0)=(47,201) := by decide +kernel
example : highPart 16 166 4200=166 ∧ lowPart 16 166 4200=0 := by decide
example : highPart 17 166 4200=158 ∧ lowPart 17 166 4200=8 := by decide
example : 8*606306357781818611670804983874091926933193537<4850450862254548893366439870992735415465548303 := by decide
example : 8*606306357781818611670804983874091926933193538≥4850450862254548893366439870992735415465548303 := by decide
LEAN
lean -j1 -s65536 -DwarningAsError=true Good.lean
echo "PASS 47 examples"
cat > Small.lean <<'LEAN'
import ShowAudit
open Window.Prefix Window.Exponents Window.K Window.Warning Window.Growing Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 32768
example : M97=base96 := by decide +kernel
LEAN
cat > Prior.lean <<'LEAN'
import ShowAudit
open Window.Prefix Window.Exponents Window.K Window.Warning Window.Growing Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 32768
example : shared=gap101 := by decide +kernel
LEAN
cat > Cut.lean <<'LEAN'
import ShowAudit
open Window.Prefix Window.Exponents Window.K Window.Warning Window.Growing Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 32768
example : gap107 / M103=55 := by decide +kernel
LEAN
cat > Row.lean <<'LEAN'
import ShowAudit
open Window.Prefix Window.Exponents Window.K Window.Warning Window.Growing Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 32768
example : ink17977.testBit 2435=true := by decide +kernel
LEAN
cat > Seventeen.lean <<'LEAN'
import ShowAudit
open Window.Prefix Window.Exponents Window.K Window.Warning Window.Growing Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 32768
example : (primes 82 16).card=17 := by decide +kernel
LEAN
cat > Modulus.lean <<'LEAN'
import ShowAudit
open Window.Prefix Window.Exponents Window.K Window.Warning Window.Growing Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 32768
example : 2^4200%83=49 := by decide +kernel
LEAN
cat > Imagined.lean <<'LEAN'
import ShowAudit
open Window.Prefix Window.Exponents Window.K Window.Warning Window.Growing Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 32768
example : Window.Prefix.countAt picked=2^4200 := by decide +kernel
LEAN
cat > Cap.lean <<'LEAN'
import ShowAudit
open Window.Prefix Window.Exponents Window.K Window.Warning Window.Growing Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 32768
example : cap 16 15=239 := by decide +kernel
LEAN
cat > Leading.lean <<'LEAN'
import ShowAudit
open Window.Prefix Window.Exponents Window.K Window.Warning Window.Growing Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 32768
example : Window.Prefix.countAt picked/2^4109=2^91 := by decide +kernel
LEAN
cat > Low.lean <<'LEAN'
import ShowAudit
open Window.Prefix Window.Exponents Window.K Window.Warning Window.Growing Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 32768
example : Window.Prefix.countAt picked%2^85=0 := by decide +kernel
LEAN
cat > Gap.lean <<'LEAN'
import ShowAudit
open Window.Prefix Window.Exponents Window.K Window.Warning Window.Growing Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 32768
example : shared/M97=17 := by decide +kernel
LEAN
cat > Early.lean <<'LEAN'
import ShowAudit
open Window.Prefix Window.Exponents Window.K Window.Warning Window.Growing Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 32768
example : floorAt 16 15 0=200 := by decide +kernel
LEAN
cat > Family.lean <<'LEAN'
import ShowAudit
open Window.Prefix Window.Exponents Window.K Window.Warning Window.Growing Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 32768
example : (family107.tail).length=19 := by decide +kernel
LEAN
cat > Last.lean <<'LEAN'
import ShowAudit
open Window.Prefix Window.Exponents Window.K Window.Warning Window.Growing Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 32768
example : card17977.q=17976 := by decide +kernel
LEAN
cat > Start.lean <<'LEAN'
import ShowAudit
open Window.Prefix Window.Exponents Window.K Window.Warning Window.Growing Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 32768
example : (primes 17 16).card=0 := by decide +kernel
LEAN
cat > Both.lean <<'LEAN'
import ShowAudit
open Window.Prefix Window.Exponents Window.K Window.Warning Window.Growing Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 32768
example : 2^4200%83=Window.Prefix.countAt picked%83 := by decide +kernel
LEAN
cat > Zero.lean <<'LEAN'
import ShowAudit
open Window.Prefix Window.Exponents Window.K Window.Warning Window.Growing Window.Hundred Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 32768
example : (Window.Growing.jump 16)=0 := by decide +kernel
LEAN
for n in Small Prior Cut Row Seventeen Modulus Imagined Cap Leading Low Gap Early Family Last Start Both Zero;do
  if lean -s65536 -j1 -DwarningAsError=true "$n.lean" > "$n.log" 2>&1;then echo "Unexpected acceptance $n";exit 1;fi
  grep -q 'decide.*proved that the proposition' "$n.log" || { head -c 500 "$n.log";exit 1; }
  echo "Rejected $n";head -c 225 "$n.log";echo
done
