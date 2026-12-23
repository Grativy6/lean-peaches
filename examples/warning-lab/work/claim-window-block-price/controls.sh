#!/usr/bin/env bash
set -euo pipefail
: "${TESTDIR:?fresh directory with compiled modules on LEAN_PATH}"
cd "$TESTDIR"
set -C
cat > Good.lean <<'LEAN'
import LabelAudit
open Window.BlockPrice Window.Beyond Window.Beyond.Filtering Window.K Window.Warning Finset
set_option exponentiation.threshold 20000
set_option maxRecDepth 8192
example : Extra 3 1 := halfway 1
example : Extra 7 1 := (one_iff _).mpr ⟨3,by decide,by decide⟩
example : Extra 23 3 := by rw [power_iff];exact ⟨by decide,11,by rw [←show (along 23 3).2=ways 23 3 by rw [along_exact]];decide +kernel⟩
example : Extra 90 2 := by rw [power_iff];exact ⟨by decide,12,by rw [←show (along 90 2).2=ways 90 2 by rw [along_exact]];decide +kernel⟩
example : Extra 33 16 := halfway 16
example : Extra 1 0 := (zero_iff _).mpr (by decide)
example : level 17=3 := by decide
example : startAt 0=672 := by decide
example : startAt (level 17)=924 := by decide
example : startAt (level 63)=924 := by decide
example : startAt (level 64)=1008 := by decide
example : 2^startAt 3 ≤ (2:ℕ)^924 := by decide
example : ¬2^startAt 3 ≤ (2:ℕ)^924-1 := by decide
example : ∀ n≤17*(2^924)^2, Extra n (2^924) ↔ n=2^925+1 := seventeen_at_boundary
example : ∀ n<2^1344, Extra n (2^672) ↔ n=2^673+1 := first_crossing
example : ∀ k n : ℕ, 924<k.log2+1 → n≤17*k^2 → (Extra n k ↔ n=2*k+1) := Window.BlockPrice.seventeen
example : ∀ k n : ℕ, 0<k → Extra n k → n≠2*k+1 → k^85 < (2^53*n)^42 :=
  fun _ _ => power_all
example : ∀ k n : ℕ, 2^672≤k → Extra n k → n≠2*k+1 → k^85 < (2^18*n)^42 :=
  fun _ _ => power_main
example : h 3=31 := by decide
example : 2*(h 3+2)=66 := by decide
example : 9*(3+8)=99 := by decide
example : accepts 84822 := (where_start _).mpr (by decide)
example : accepts 85110 := (where_start _).mpr (by decide)
example : ¬accepts 84821 := by rw [where_start];decide
example : ¬accepts 85111 := by rw [where_start];decide
example : phase 0 0=84822 := by decide
example : phase 16 16=85110 := by decide
example : phase 8 8=84966 := by decide
example : OnPlans accepts 17 17 := (seventeen_or_289 _).1.mpr (by decide)
example : ¬OnPlans accepts 17 16 := by rw [(seventeen_or_289 _).1];decide
example : Names accepts 289 := (seventeen_or_289 _).2.mpr (by decide)
example : ¬Names accepts 288 := by rw [(seventeen_or_289 _).2];decide
example : OnPlans accepts 17 (2^5) := (bits 5).1.mpr (by decide)
example : Names accepts (2^9) := (bits 9).2.mpr (by decide)
example : ∀ i, Known 17 accepts (fun x => ∃ j, phase i j=x) := allowed
LEAN
lean -j1 -s65536 -DwarningAsError=true Good.lean
echo "PASS 35 examples"
cat > Start.lean <<'LEAN'
import LabelAudit
open Window.BlockPrice Window.Beyond Window.Beyond.Filtering Window.K Window.Warning Finset
set_option exponentiation.threshold 20000
set_option maxRecDepth 8192
example : startAt 0=671 := by decide +kernel
LEAN
cat > Price.lean <<'LEAN'
import LabelAudit
open Window.BlockPrice Window.Beyond Window.Beyond.Filtering Window.K Window.Warning Finset
set_option exponentiation.threshold 20000
set_option maxRecDepth 8192
example : startAt (level 17)=925 := by decide +kernel
LEAN
cat > Third.lean <<'LEAN'
import LabelAudit
open Window.BlockPrice Window.Beyond Window.Beyond.Filtering Window.K Window.Warning Finset
set_option exponentiation.threshold 20000
set_option maxRecDepth 8192
example : level 63=4 := by decide +kernel
LEAN
cat > All.lean <<'LEAN'
import LabelAudit
open Window.BlockPrice Window.Beyond Window.Beyond.Filtering Window.K Window.Warning Finset
set_option exponentiation.threshold 20000
set_option maxRecDepth 8192
example : level 64=3 := by decide +kernel
LEAN
cat > Size.lean <<'LEAN'
import LabelAudit
open Window.BlockPrice Window.Beyond Window.Beyond.Filtering Window.K Window.Warning Finset
set_option exponentiation.threshold 20000
set_option maxRecDepth 8192
example : h 3=32 := by decide +kernel
LEAN
cat > Scale.lean <<'LEAN'
import LabelAudit
open Window.BlockPrice Window.Beyond Window.Beyond.Filtering Window.K Window.Warning Finset
set_option exponentiation.threshold 20000
set_option maxRecDepth 8192
example : 2*(h 3+2)=65 := by decide +kernel
LEAN
cat > Left.lean <<'LEAN'
import LabelAudit
open Window.BlockPrice Window.Beyond Window.Beyond.Filtering Window.K Window.Warning Finset
set_option exponentiation.threshold 20000
set_option maxRecDepth 8192
example : accepts 84821 := by rw [where_start];decide +kernel
LEAN
cat > Right.lean <<'LEAN'
import LabelAudit
open Window.BlockPrice Window.Beyond Window.Beyond.Filtering Window.K Window.Warning Finset
set_option exponentiation.threshold 20000
set_option maxRecDepth 8192
example : accepts 85111 := by rw [where_start];decide +kernel
LEAN
cat > Center.lean <<'LEAN'
import LabelAudit
open Window.BlockPrice Window.Beyond Window.Beyond.Filtering Window.K Window.Warning Finset
set_option exponentiation.threshold 20000
set_option maxRecDepth 8192
example : phase 8 8=84965 := by decide +kernel
LEAN
cat > Low.lean <<'LEAN'
import LabelAudit
open Window.BlockPrice Window.Beyond Window.Beyond.Filtering Window.K Window.Warning Finset
set_option exponentiation.threshold 20000
set_option maxRecDepth 8192
example : OnPlans accepts 17 (2^4) := by rw [(bits 4).1];decide +kernel
LEAN
cat > High.lean <<'LEAN'
import LabelAudit
open Window.BlockPrice Window.Beyond Window.Beyond.Filtering Window.K Window.Warning Finset
set_option exponentiation.threshold 20000
set_option maxRecDepth 8192
example : Names accepts (2^8) := by rw [(bits 8).2];decide +kernel
LEAN
cat > Missing.lean <<'LEAN'
import LabelAudit
open Window.BlockPrice Window.Beyond Window.Beyond.Filtering Window.K Window.Warning Finset
set_option exponentiation.threshold 20000
set_option maxRecDepth 8192
example : Names accepts 288 := by rw [(seventeen_or_289 _).2];decide +kernel
LEAN
for n in Start Price Third All Size Scale Left Right Center Low High Missing;do
  if lean -s65536 -j1 -DwarningAsError=true "$n.lean" > "$n.log" 2>&1;then echo "Unexpected acceptance $n";exit 1;fi
  grep -q 'decide.*proved that the proposition' "$n.log" || { head -c 445 "$n.log";exit 1; }
  echo "Rejected $n";head -c 220 "$n.log";echo
done
