#!/usr/bin/env bash
set -euo pipefail
: "${TESTDIR:?fresh directory with the compiled modules on LEAN_PATH}"
cd "$TESTDIR"
set -C
cat > Good.lean <<'LEAN'
import FlowPriceAudit
open Window.Addresses Window.High Window.K Window.Warning Window.Block Window.OddSurvey
set_option maxRecDepth 3000
set_option exponentiation.threshold 2048
example : (states 137 12 0).card=2560 := twelve_count
example : (states 137 13 0).card=2816 := (future_zero 13).mpr le_rfl
example : (states 137 13 4096).card=2304 := next_one
example : (states 137 274 0).card=2816 := at_274
example : (states 137 9000 8192).card=2816 := (future_count (by decide) 9000).mpr (by decide)
example : (states 137 11 0).card<2816 := small_before (by decide)
example : (freeSet short137 134).card=32 := free137
example : Window.Census.mixed 137 12 0=32 := allocation_137.1
example : Window.Census.locked 137 12 0=1392 := allocation_137.2.1
example : Window.Census.locked 137 12 4096=1136 := allocation_137.2.2
example : Window.Cover.Given 137 13 0 12 := (receiver_137 _ _ _ le_rfl (dvd_zero _)).mpr le_rfl
example : ¬Window.Cover.Given 137 13 0 11 := by rw [receiver_137 _ _ _ le_rfl (dvd_zero _)];decide
example : Window.Cover.Given 137 13 1 5 := (receiver_odd137 _ _ _ (by decide) (by decide)).mpr le_rfl
example : Supported 137 short137 (request short137 134) 274 := (exact_plan _ (by decide)).1
example : ¬Supported 137 short137 (fun _ => 12) 274 := by rw [exact_flat _ _ (by decide)];decide
example : billBits short137 134=351 := short_numbers.2.2.2.1
example : rowBits short137=997 := short_numbers.2.2.2.2
example : 137*13-351=(1430:ℕ) := by decide
example : radius short137 98=12 := last_pair.2.2.2.2.1
example : common 98 2146=11 := last_pair.2.2.2.2.2.2
example : (states 16 10 411).card=16 := (public16 _ _ (by decide)).mpr (by decide)
example : (states 18 10 0).card=168 := (public18 _ _ (by decide)).mpr (by decide)
example : (states 20 9 0).card=112 := (public20 _ _ (by decide)).mpr (by decide)
example : (states 22 7 0).card=180 := (public22 _ _ (by decide)).mpr (by decide)
example : (states 42 10 0).card=624 := (public42 _ _ (by decide)).mpr (by decide)
example : (states 3 6 0).card=17 := (public3 _ _ (by decide)).mpr (by decide)
example : (states 17 5 0).card=64 := (public17 _ _ (by decide)).mpr (by decide)
example : HasDepth (23-7) 4 := real_return
example : ¬ Extra (41+2^41) 20 := counterfeit.2
example : Observed (twoNodes 3) (lengths (twoNodes 3) 7) 8 := (before_edge 3).2.1
example : ¬Passes (rootsAt (twoNodes 3)) 7 8 := (before_edge 3).2.2
example : ¬Separated (twoNodes 3) (lengths (twoNodes 3) 8) := (touching_edge 3).2
example : blanks 7 137=5 := by decide +kernel
LEAN
lean -j1 -s65536 -DwarningAsError=true Good.lean
echo "PASS 33 controls"
for n in Early Child Lost Price Label Word Mixed Free Near Reader Power Zero;do
  cat > "$n.lean" <<'LEAN'
import FlowPriceAudit
open Window.Addresses Window.High Window.K Window.Warning Window.Block Window.OddSurvey
set_option maxRecDepth 3000
set_option exponentiation.threshold 2048
LEAN
done
echo 'example : (states 137 12 0).card=2816 := by rw [twelve_count];decide' >> Early.lean
echo 'example : (states 137 13 4096).card=2816 := by rw [next_one];decide' >> Child.lean
echo 'example : (states 137 274 0).card=137 := by rw [at_274];decide' >> Lost.lean
echo 'example : billBits short137 134=350 := by rw [short_numbers.2.2.2.1];decide' >> Price.lean
echo 'example : rowBits short137=998 := by rw [short_numbers.2.2.2.2];decide' >> Label.lean
echo 'example : Supported 137 short137 (fun _ => 12) 13 := by rw [exact_flat _ _ le_rfl];decide' >> Word.lean
echo 'example : Window.Census.mixed 137 12 0=31 := by rw [allocation_137.1];decide' >> Mixed.lean
echo 'example : (freeSet short137 134).card=16 := by rw [free137];decide' >> Free.lean
echo 'example : common 98 2146=12 := by rw [last_pair.2.2.2.2.2.2];decide' >> Near.lean
echo 'example : Window.Cover.Given 137 13 0 11 := by rw [receiver_137 _ _ _ le_rfl (dvd_zero _)];decide' >> Reader.lean
echo 'example : clears (41+2^41) 20 (2^42) := by decide' >> Power.lean
echo 'example : blanks 7 137=4 := by decide' >> Zero.lean
for n in Early Child Lost Price Label Word Mixed Free Near Reader Power Zero;do
  if lean -j1 -DwarningAsError=true "$n.lean" > "$n.log" 2>&1;then echo "Unexpected acceptance $n";exit 1;fi
  grep -q 'decide.*proved that the proposition' "$n.log" || { head -c 445 "$n.log";exit 1; }
  echo "Rejected $n";head -c 155 "$n.log";echo
done
