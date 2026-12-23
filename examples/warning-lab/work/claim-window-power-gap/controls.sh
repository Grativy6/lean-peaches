#!/usr/bin/env bash
set -euo pipefail
: "${TESTDIR:?fresh directory with compiled modules on LEAN_PATH}"
cd "$TESTDIR"
set -C
cat > Good.lean <<'LEAN'
import PowerAudit
open Window.PowerGap Window.Beyond Window.Beyond.Filtering Window.K Window.Warning Finset
set_option exponentiation.threshold 20000
set_option maxRecDepth 8192
example : Extra 3 1 := halfway 1
example : Extra 7 1 := (one_iff _).mpr ⟨3,by decide,by decide⟩
example : Extra 23 3 := by rw [power_iff];exact ⟨by decide,11,by rw [←show (along 23 3).2=ways 23 3 by rw [along_exact]];decide +kernel⟩
example : Extra 90 2 := by rw [power_iff];exact ⟨by decide,12,by rw [←show (along 90 2).2=ways 90 2 by rw [along_exact]];decide +kernel⟩
example : Extra 33 16 := halfway 16
example : Extra 1 0 := (zero_iff _).mpr (by decide)
example : Close 17 4913 83521 17 1 := by constructor <;> decide
example : |∑ t∈range 17,bias 4913 1 (289+t)| ≤ 9 :=
  chunk (by constructor <;> decide : Close 17 4913 (1*289^2) 17 1) (by decide) (by decide)
    (by decide) (by decide)
example : |∑ t∈range 42,bias (42^3) 1 (42^2+t)| ≤ 9 :=
  chunk (by constructor <;> decide : Close 42 (42^3) (1*(42^2)^2) 42 1) (by decide)
    (by decide) (by decide) (by decide)
example : rem 4913 1 289=0 := by decide +kernel
example : rem 4913 1 305=33/305 := by decide +kernel
example : bias 4913 1 289=(-1:ℚ) := by decide +kernel
example : readings 959 60 137 1 6=1 := by decide +kernel
example : readings 8220 60 137 1 6=5 := by decide +kernel
example : readings 8280 60 137 1 6=0 := by decide +kernel
example : readings 8279 60 137 1 6=5 := by decide +kernel
example : ideal 60 1 6=137 := by decide +kernel
example : level 17=3 := by decide
example : level 137=4 := by decide
example : startAt 0=8192 := by decide
example : startAt (level 17)=11264 := by decide
example : startAt (level 137)=12288 := by decide
example : startAt (level 63)=11264 := by decide
example : startAt (level 64)=12288 := by decide
example : 2^startAt 3 ≤ (2:ℕ)^11264 := by decide
example : ¬2^startAt 3 ≤ (2:ℕ)^11264-1 := by decide
example : ∀ n≤17*(2^11264)^2, Extra n (2^11264) ↔ n=2^11265+1 := seventeen_at_boundary
example : ∀ n<2^16384, Extra n (2^8192) ↔ n=2^8193+1 := first_crossing
example : ∀ k n : ℕ, 11264<k.log2+1 → n≤17*k^2 → (Extra n k ↔ n=2*k+1) := seventeen_again
example : ∀ k n : ℕ, 0<k → Extra n k → n≠2*k+1 → k^1025 < (2^62*n)^512 :=
  fun _ _ => power_all
example : ∀ k n : ℕ, 2^8192≤k → Extra n k → n≠2*k+1 → k^1025 < (2^18*n)^512 :=
  fun _ _ => power_main
example : bands 0=46 := by decide
example : bands 3=64 := by decide
example : 3*(bands 3+2)=198 := by decide
example : 45*(3+8)=495 := by decide
example : (2*3:ℚ)≤5*mass (2^3) := more_mass 3
example : (18:ℚ)*8≤mass (breadth 0 ^ 45) :=
  le_trans (by norm_num [bands] : (18:ℚ)*8≤↑(3*(bands 0+2):ℕ)) (weight_size 0).enough
example : ∀ q : ℕ, 0<q → |∑ t∈range q,bias (q^3) 1 (q^2+t)|≤9 := by
  intro q pq
  have h : Close q (q^3) (1*(q^2)^2) q 1 := by
    refine ⟨pq,le_rfl,?_,?_⟩ <;> apply le_add_right <;> exact le_of_eq (by ring)
  exact chunk h (by simp) (by decide) (by positivity) (le_of_eq (by ring))
LEAN
lean -j1 -s65536 -DwarningAsError=true Good.lean
echo "PASS 38 examples"
for n in Start Price Third All Size Scale Remainder Sign Uniform Round Last Length;do
  cat > "$n.lean" <<'LEAN'
import PowerAudit
open Window.PowerGap Window.Beyond Window.Beyond.Filtering Window.K Window.Warning Finset
set_option exponentiation.threshold 20000
set_option maxRecDepth 8192
LEAN
done
echo 'example : startAt 0=8191 := by decide +kernel' >> Start.lean
echo 'example : startAt (level 17)=11265 := by decide +kernel' >> Price.lean
echo 'example : level 63=4 := by decide +kernel' >> Third.lean
echo 'example : level 64=3 := by decide +kernel' >> All.lean
echo 'example : bands 3=65 := by decide +kernel' >> Size.lean
echo 'example : 3*(bands 3+2)=197 := by decide +kernel' >> Scale.lean
echo 'example : rem 4913 1 289=1 := by rw [show rem 4913 1 289=0 from by decide +kernel];norm_num' >> Remainder.lean
echo 'example : bias 4913 1 289=1 := by rw [show bias 4913 1 289=(-1:ℚ) from by decide +kernel];norm_num' >> Sign.lean
echo 'example : rem 4913 1 305=1/17 := by rw [show rem 4913 1 305=33/305 from by decide +kernel];norm_num' >> Uniform.lean
echo 'example : readings 8220 60 137 1 6=1 := by rw [show readings 8220 60 137 1 6=5 from by decide +kernel];norm_num' >> Round.lean
echo 'example : readings 8280 60 137 1 6=5 := by rw [show readings 8280 60 137 1 6=0 from by decide +kernel];norm_num' >> Last.lean
echo 'example : ideal 60 1 6=136 := by rw [show ideal 60 1 6=137 from by decide +kernel];norm_num' >> Length.lean
for n in Start Price Third All Size Scale Remainder Sign Uniform Round Last Length;do
  if lean -s65536 -j1 -DwarningAsError=true "$n.lean" > "$n.log" 2>&1;then echo "Unexpected acceptance $n";exit 1;fi
  if [[ "$n" =~ ^(Remainder|Sign|Uniform|Round|Last|Length)$ ]]; then
    grep -qx '⊢ False' "$n.log" || { head -c 445 "$n.log";exit 1; }
  else
    grep -q 'decide.*proved that the proposition' "$n.log" || { head -c 445 "$n.log";exit 1; }
  fi
  echo "Rejected $n";head -c 220 "$n.log";echo
done
