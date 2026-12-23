#!/usr/bin/env bash
set -euo pipefail
: "${TESTDIR:?fresh directory with compiled modules on LEAN_PATH}"
cd "$TESTDIR"
set -C
cat > Good.lean <<'LEAN'
import ScaleAudit
open Window.Beyond Window.Beyond.Filtering Window.K Window.Warning Finset
set_option maxRecDepth 6000
set_option exponentiation.threshold 4096
example : Extra 7 1 := (one_iff _).mpr ⟨3,by decide,by decide⟩
example : Extra 90 2 := by rw [power_iff];exact ⟨by decide,12,by rw [←show (along 90 2).2=ways 90 2 by rw [along_exact]];decide +kernel⟩
example : Extra 23 3 := by rw [power_iff];exact ⟨by decide,11,by rw [←show (along 23 3).2=ways 23 3 by rw [along_exact]];decide +kernel⟩
example : Extra 33 16 := halfway _
example : 23≤3*3^2 := by decide
example : Near 2025 17 21 := by constructor <;> decide
example : Near 2025 17 22 := by constructor <;> decide
example : Near 2025 17 23 := by constructor <;> decide
example : Near 2025 17 24 := by constructor <;> decide
example : depthAt 2025 21=96 := by decide
example : depthAt 2025 22=92 := by decide
example : depthAt 2025 23=88 := by decide
example : depthAt 2025 24=84 := by decide
example : displacement 2025 17 21 22=25 := by decide
example : displacement 2025 17 22 23=17 := by decide
example : displacement 2025 17 23 24=9 := by decide
example : factor 3=220 := by decide
example : level 0=1 := by decide
example : level 1=1 := by decide
example : level 16=3 := by decide
example : level 17=3 := by decide
example : level 63=3 := by decide
example : level 64=4 := by decide
example : level 137=4 := by decide
example : budgetBits (level 17)=2654 := by decide
example : budgetBits (level 137)=2896 := by decide
example : ∀ k n : ℕ, 0<k → 2^2654≤k.log2+1 → n≤17*k^2 → (Extra n k ↔ n=2*k+1) :=
  seventeen_square
example : ∀ x, 0<x → 2^2896≤x.log2+1 → ∀ n≤137*x^2, Extra n x ↔ n=2*x+1 :=
  fun k pos big n le => given_multiple 137 k n pos big le
example : ∀ᶠ k : ℕ in Filter.atTop, ∀ n≤42*k^2, Extra n k ↔ n=2*k+1 := beyond 42
example : ∀ k n : ℕ, 0<k → Extra n k → n≠2*k+1 → k^242*(n.log2+1)<(2^47*n)^121 :=
  fun _ _ => every_row
example : ((Icc 1 64).filter (fun i => i ∣ 144)).card=13 := by decide +kernel
example : (∑ j∈Ico 11 44, 100/j) ≤ 200 := harmonic_band 11 100 2 (by decide)
example : (210:ℕ).totient=48 := by decide
example : Price 2 (2^24) := short_price (by decide)
example : (2:ℚ)≤mass (2^(4*2)) := funded 2
example : occurs 99 30 6=5 := by decide +kernel
example : occurs 0 17 1=17 := by decide +kernel
example : occurs 17 0 3=0 := by decide +kernel
LEAN
lean -j1 -s65536 -DwarningAsError=true Good.lean
echo "PASS 38 examples"
for n in Start Pair Cost Offset Zero Base Boundary Early Band Short Right Square;do
  cat > "$n.lean" <<'LEAN'
import ScaleAudit
open Window.Beyond Window.Beyond.Filtering Window.K Window.Warning Finset
set_option maxRecDepth 6000
set_option exponentiation.threshold 4096
LEAN
done
echo 'example : depthAt 2025 21=95 := by decide' >> Start.lean
echo 'example : depthAt 2025 23=92 := by decide' >> Pair.lean
echo 'example : displacement 2025 17 21 22=displacement 2025 17 22 23 := by decide' >> Cost.lean
echo 'example : displacement 2025 17 23 24=8 := by decide' >> Offset.lean
echo 'example : level 0=0 := by decide' >> Zero.lean
echo 'example : level 16=2 := by decide' >> Base.lean
echo 'example : level 64=3 := by decide' >> Boundary.lean
echo 'example : budgetBits (level 17)=2653 := by decide' >> Early.lean
echo 'example : factor 3=219 := by decide' >> Band.lean
echo 'example : occurs 99 30 6=6 := by decide +kernel' >> Short.lean
echo 'example : occurs 17 0 3=1 := by decide +kernel' >> Right.lean
echo 'example : 23>3*3^2 := by decide' >> Square.lean
for n in Start Pair Cost Offset Zero Base Boundary Early Band Short Right Square;do
  if lean -s65536 -j1 -DwarningAsError=true "$n.lean" > "$n.log" 2>&1;then echo "Unexpected acceptance $n";exit 1;fi
  grep -q 'decide.*proved that the proposition' "$n.log" || { head -c 445 "$n.log";exit 1; }
  echo "Rejected $n";head -c 155 "$n.log";echo
done
