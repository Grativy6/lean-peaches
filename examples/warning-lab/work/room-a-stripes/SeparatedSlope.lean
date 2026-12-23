import DeepRoutes

noncomputable section
namespace Stripes.Reentry
open Center Density Frequency Moments Finset Run Seeds

variable {A a n p d m N k l b e y j t u q D B W : ℕ}

open Stripes.Continue Deep

theorem more_terms (A k i : ℕ) (le : k ≤ N) :
    moment A k i = ∑ j ∈ (range (N+1)).erase A, (w k j:ℚ)/((A:ℚ)-j)^i := by
  unfold moment
  apply sum_subset (erase_subset_erase _ (range_mono (by omega)))
  intro j inside out
  have top : k < j := by
    by_contra! bad
    exact out (mem_erase.mpr ⟨(mem_erase.mp inside).1,mem_range_succ_iff.mpr bad⟩)
  simp [w,Nat.choose_eq_zero_of_lt top]

/-- The tail after the short product is too high to change the
    distinguishing digit of the second moment on a separated path. -/
theorem square_tail (s : Live k a n p d m y) (r : Reach d p (m+1) N) :
    High (moment (addr a d y) k 2 -
      ∑ j ∈ range (N+1), (w k j:ℚ)/((addr a d y:ℚ)-j)^2) ((m:ℤ)-p) := by
  have far : N < addr a d y := away s.odd r.short
  have sub : range (N+1) ⊆ (range (max k N+1)).erase (addr a d y) := by
    intro i h
    have := mem_range_succ_iff.mp h
    exact mem_erase.mpr ⟨by omega,mem_range_succ_iff.mpr (by omega)⟩
  rw [more_terms _ _ _ (le_max_left k N),← sum_sdiff_eq_sub sub]
  apply High.sum
  intro i hi
  obtain ⟨inside,out⟩ := mem_sdiff.mp hi
  obtain ⟨diff,top⟩ := mem_erase.mp inside
  have large : N < i := by rw [mem_range] at out;omega
  have le : i ≤ k := by have := mem_range_succ_iff.mp top;omega
  obtain ⟨v,cap,price⟩ := natural_difference diff.symm
  apply ((weight le).div price.sq).high.of_le
  have limit := r.budget
  have := s.root.terms
  unfold baseOrder at limit
  rcases lt_or_gt_of_ne diff with l|h
  · rw [max_eq_left l.le] at cap
    have hi := Nat.log_lt_of_lt_pow
      (by omega : addr a d y ≠ 0) (address s.root.seed.1 s.bound)
    omega
  rw [max_eq_right h.le] at cap
  have := three_log i
  omega

theorem truncated (s : Live k a n p d m y) (r : Reach d p (m+1) N) :
    (2:ℚ)^d*2^d * (∑ j ∈ range (N+1), (w k j:ℚ)/((addr a d y:ℚ)-j)^2) =
      (w k a:ℚ)/((y:ℚ)*y)+(2:ℚ)^d*2^d * restSlope k a d N y y := by
  have low := (le_min_iff.mp (s.root.parent r.cover r.short).1).2
  rw [← add_sum_erase _ _ (mem_range_succ_iff.mpr low),mul_add]
  congr 1
  · simp only [addr,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,add_sub_cancel_left]
    have odd := (odd_price s.odd).ne
    field_simp
  simp only [restSlope,span,addr,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    Moments.outside,pow_two]

theorem slope_error (s : Live k a n p d m y) (short : N < 2^d) :
    High ((2:ℚ)^d*2^d * (restSlope k a d N y y-restSlope k a d N y (y+2^m)))
      ((baseOrder d p:ℤ)+m+1) := by
  have d2 : Exact ((2:ℚ)^d) d := by simpa using pow_cost d 1
  have m2 : Exact ((2:ℚ)^m) m := by simpa using pow_cost m 1
  rw [restSlope,restSlope,← sum_sub_distrib,mul_sum]
  apply High.sum
  intro j inside
  obtain ⟨v,lt,price,all⟩ := span_order s.root short inside
  obtain ⟨h,wt,room⟩ := weight_margin s.root (mem_erase.mp inside).1 lt price
  have X := all y
  have Y := all (y+2^m)
  have eq : (w k j:ℚ)/(span a d j y*span a d j y) -
      (w k j:ℚ)/(span a d j y*span a d j (y+2^m)) =
      (w k j:ℚ)*(2^d*2^m)/(span a d j y*span a d j y*span a d j (y+2^m)) := by
    have := X.ne
    have := Y.ne
    field_simp
    unfold span
    push_cast
    ring
  rw [eq]
  have upper := (wt.mul (d2.mul m2).high).div ((X.mul X).mul Y)
  exact ((d2.mul d2).high.mul upper).of_le (by
    have := s.root.terms
    unfold baseOrder
    omega)

end Stripes.Reentry
