import SlopeMotion

noncomputable section
namespace Stripes.Deep
open Stripes.Continue Center Density Frequency Moments Run Reflection Finset

variable {a n p d m N k l x y z q j u v : ℕ}

/-- The difference between secants on the two half-intervals.
    Here X,Y,Z,W are four equally spaced denominators. -/
theorem step_identity {X Y Z W h : ℚ} (x0 : X≠0) (y0 : Y≠0) (z0 : Z≠0) (w0 : W≠0)
    (inc : Y*W-X*Z=h*(Y+Z)) (b : ℚ) :
    b/(X*Z)-b/(Y*W)=(b*h*(Y+Z))/((X*Y)*(Z*W)) := by
  field_simp
  linear_combination b*inc

theorem weight_margin (t : Transfer k a n p d) (out : j ≠ a) (below : u < d)
    (price : Exact ((a:ℚ)-j) u) :
    ∃ r : ℤ, High (w k j:ℚ) r ∧ 3*(u:ℤ)+1 ≤ r+d+p := by
  by_cases atTwo : j=2
  · subst j
    have high := t.terms.2.2.2.2.of_le (t.shape.restrictions k).1
    have cost := (t.shape.forced_bit (Nat.mod_lt k (by decide : 0<2)) rfl high).2
    have := price.unique (show Exact ((a:ℚ)-(2:ℕ)) p by simpa using t.shape.two)
    have := room t
    exact ⟨_,cost.high,by omega⟩
  have cheap : High (w k j:ℚ) j := by
    by_cases fit : j ≤ k
    · exact (weight fit).high.of_le (by omega)
    simp [w,Nat.choose_eq_zero_of_lt (by omega : k<j),High]
  refine ⟨j,cheap,?_⟩
  by_cases zero : j=0
  · subst j
    have := price.unique (show Exact ((a:ℚ)-(0:ℕ)) 1 by simpa using t.shape.zero)
    have := t.terms.1
    omega
  have := denominator_bound t.shape (by omega) atTwo out price
  omega

theorem ordinary_spacing (t : Transfer k a n p d) (short : N < 2^d)
    (y m : ℕ) :
    High ((2:ℚ)^d*2^d *
      (restSlope k a d N y (y+2^(m+1))-
       restSlope k a d N (y+2^m) (y+2^m+2^(m+1)))) ((baseOrder d p:ℤ)+m+2) := by
  have d2 : Exact ((2:ℚ)^d) d := by simpa using pow_cost d 1
  have m2 : Exact ((2:ℚ)^m) m := by simpa using pow_cost m 1
  rw [restSlope,restSlope,← sum_sub_distrib,mul_sum]
  apply High.sum
  intro j mem
  obtain ⟨u,lt,price,all⟩ := span_order t short mem
  obtain ⟨r,wt,lo⟩ := weight_margin t (mem_erase.mp mem).1 lt price
  have X := all y
  have Y := all (y+2^m)
  have Z := all (y+2^(m+1))
  have W := all (y+2^m+2^(m+1))
  rw [step_identity X.ne Y.ne Z.ne W.ne (h:=(2:ℚ)^d*2^m)
    (by unfold span;push_cast;ring)]
  have above := (wt.mul (d2.mul m2).high).mul (Y.high.add Z.high)
  have below := (X.mul Y).mul (Z.mul W)
  exact ((d2.mul d2).high.mul (above.div below)).of_le
    (by have := room t;unfold baseOrder;omega)

theorem middle_high (odd : Odd y) (pos : 1 ≤ m) :
    High (((y+2^m:ℕ):ℚ)+((y+2^(m+1):ℕ):ℚ)) 1 ∧
      (High (((y+2^m:ℕ):ℚ)+((y+2^(m+1):ℕ):ℚ)) 2 ↔ m=1) := by
  have dv : 2 ∣ 2^m := dvd_trans (by decide : 2 ∣ 2^1) (pow_dvd_pow _ pos)
  have h (j : ℕ) :
      High (((y+2^m:ℕ):ℚ)+((y+2^(m+1):ℕ):ℚ)) j ↔ 2^j ∣ y+2^m+(y+2^(m+1)) := by
    rw [← Nat.cast_add,← Int.cast_natCast,high_int]
    exact_mod_cast Iff.rfl
  have two := h 1
  have four := h 2
  norm_num only [Nat.cast_one,Nat.cast_ofNat] at two four
  rw [two,four,pow_succ]
  obtain ⟨i,hi⟩ := odd
  by_cases first : m=1
  · subst m;omega
  have more := pow_dvd_pow 2 (by omega : 2 ≤ m)
  omega

end Stripes.Deep
