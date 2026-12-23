#!/usr/bin/env bash
set -euo pipefail
: "${TESTDIR:?fresh directory with the compiled modules on LEAN_PATH}"
cd "$TESTDIR"
set -C
cat > Good.lean <<'LEAN'
import MenuAudit
open Window.Menu Window.Growing Window.K Window.Warning
set_option maxRecDepth 10000
set_option exponentiation.threshold 5000
example : Trust 19 0 := (trust_iff (by decide)).mpr (by decide)
example : TrustHistory 17 1 := (history_iff (by decide)).mpr (by decide)
example : ¬Trust 2 2 := by rw [trust_iff (by decide)];decide
example : ¬TrustHistory 100 18 := by rw [history_iff (by decide)];decide
example : Realizes 2 12 := ⟨90,by decide,by rw [show ways 90 2=(along 90 2).2 by rw [along_exact]];decide +kernel⟩
example : Realizes 3 11 := ⟨23,by decide,by rw [show ways 23 3=(along 23 3).2 by rw [along_exact]];decide +kernel⟩
example : Realizes 18 36 := ⟨37,by decide,(odd_half 18).1⟩
example : ¬Realizes 18 4068 := (seven_ledgers ⟨2,by decide⟩ 0).2
example : Ledger seven 22 4076 := (seven_ledgers ⟨4,by decide⟩ 0).1
example : ¬Attainable 22 67 4076 := one_digit ⟨4,by decide⟩ 0
example : ¬Attainable 26 67 9628 := one_digit ⟨6,by decide⟩ 1
example : Attainable 18 19 28 := first18 _
example : ¬Attainable 18 361 28 := by rw [show 361=(19:ℕ)^2 by decide,depth2_18];decide
example : Attainable 18 (19^2) 352 := late_loss.1
example : ¬Attainable 18 (19^3) 352 := late_loss.2.1
example : Attainable 18 (19^3) 694 := late_loss.2.2
example : Attainable 22 (29^42) 818 := second_lens.1.1 42
example : ¬Attainable 22 37 818 := second_lens.1.2
example : Attainable 26 (37^42) 1349 := second_lens.2.1 42
example : ¬Attainable 26 61 1349 := second_lens.2.2
example : carries 2 3 7 7=false := by rw [carries,(odd_half 3).1];decide
example : ¬Extra (echo 2 3 6 7 7) 3 := echo_misses (by decide) (by decide) (odd_half 3).1 _
example : Together 2 3 7 (echo 2 3 6 7 7) 7 := echo_full 7 3 6 2 7
example : ¬(∃ f : ℕ → Unit, Separates 2 3 7 6 f) := by
  rw [one_bit_exact _ _ _ _ (by decide) (by decide) ⟨7,by decide,(odd_half 3).1⟩ (by decide)]
  exact not_nontrivial_iff_subsingleton.mpr inferInstance
LEAN
lean -s65536 -j1 -DwarningAsError=true Good.lean
echo "PASS 24 controls"
for n in Last History Omit Gate Late Early Edge Delay Wrong Eighth Overflow;do
  cat > "$n.lean" <<'LEAN'
import MenuAudit
open Window.Menu Window.Growing Window.K Window.Warning
set_option maxRecDepth 10000
set_option exponentiation.threshold 5000
LEAN
done
echo 'example : Trust 2 2 := by rw [trust_iff (by decide)];decide' >> Last.lean
echo 'example : TrustHistory 10 3 := by rw [history_iff (by decide)];decide' >> History.lean
echo 'example : ¬Attainable 18 (19^2) 352 := by rw [depth2_18];decide' >> Omit.lean
echo 'example : Attainable 18 (19^2) 28 := by rw [depth2_18];decide' >> Gate.lean
echo 'example : Attainable 18 (19^3) 352 := by rw [third18 (by decide)];decide +kernel' >> Late.lean
echo 'example : ¬Attainable 18 (19^3) 694 := by rw [third18 (by decide)];decide +kernel' >> Early.lean
echo 'example : Attainable 22 29 23 := by rw [first22];decide' >> Edge.lean
echo 'example : ¬Attainable 22 (29^(40+2)) 818 := by rw [recovery22 (by decide)];decide' >> Delay.lean
echo 'example : Attainable 26 (37^2) 53 := by rw [recovery26 (by decide) 0];decide' >> Wrong.lean
echo 'example : 67∈seven := by decide' >> Eighth.lean
echo 'example : carries 2 3 7 7=true := by rw [carries,(odd_half 3).1];decide' >> Overflow.lean
for n in Last History Omit Gate Late Early Edge Delay Wrong Eighth Overflow;do
  if lean -j1 -DwarningAsError=true "$n.lean" > "$n.log" 2>&1;then echo "Unexpected acceptance $n";exit 1;fi
  grep -q 'decide.*proved that the proposition' "$n.log" || { head -c 445 "$n.log";exit 1; }
  echo "Rejected $n";head -c 155 "$n.log";echo
done
