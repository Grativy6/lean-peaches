import PoleDigits

/- The last differing binary place of two endpoints picks one
   factor in their half-open interval. -/
namespace Stripes.Stride

variable {x y r i j m d u : ℕ}

def Crosses (x y r : ℕ) := x/2^r < y/2^r ∧ x/2^(r+1)=y/2^(r+1)

theorem crosses (lt : x < y) : ∃ r, Crosses x y r := by
  let P := fun r : ℕ => x/2^r < y/2^r
  let r := Nat.findGreatest P y.log2
  have yes : P r := Nat.findGreatest_spec (Nat.zero_le _) (by simp [P,lt] : P 0)
  refine ⟨r,yes,le_antisymm (Nat.div_le_div_right lt.le) ?_⟩
  by_contra! h
  have pos : 0 < y/2^(r+1) := lt_of_le_of_lt (Nat.zero_le _) h
  have bound := (Nat.le_log2 (by omega : y ≠ 0)).mpr
    ((Nat.le_div_iff_mul_le (Nat.two_pow_pos (r+1))).mp pos |>.trans' (Nat.one_mul _).symm.le)
  have bad : r+1 ≤ r := Nat.le_findGreatest bound (show P (r+1) from h)
  omega

theorem cross_count (h : Crosses x y r) : y/2^r=x/2^r+1 := by
  obtain ⟨lo,hi⟩ := h
  rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at hi
  omega

theorem only (h : Crosses x y r) (lo : x < j) (hi : j ≤ y)
    (dv : 2^r ∣ j) : j=(y/2^r)*2^r := by
  have eq := Nat.div_mul_cancel dv
  have left := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r)).mpr
    (show x < j/2^r*2^r from lo.trans_eq eq.symm)
  have right : j/2^r ≤ y/2^r := Nat.div_le_div_right hi
  rw [show y/2^r=j/2^r by have := cross_count h;omega]
  exact eq.symm

theorem unique_peak (h : Crosses x y r) :
    ∃ i, x < i ∧ i ≤ y ∧ OrderTwo r (i:ℤ) ∧
      ∀ j, x < j → j ≤ y → j ≠ i → ¬2^r ∣ j := by
  let i := y/2^r*2^r
  have lo : x < i := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r)).mp h.1
  have hi : i ≤ y := Nat.div_mul_le_self _ _
  have exactAt : OrderTwo r (i:ℤ) := by
    have dv : 2^r ∣ i := dvd_mul_left _ _
    refine ⟨by exact_mod_cast dv,?_⟩
    intro extra
    have div : 2^(r+1) ∣ i := by exact_mod_cast extra
    have eq := Nat.div_mul_cancel div
    have above := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (r+1))).mpr
      (show x < i/2^(r+1)*2^(r+1) from lo.trans_eq eq.symm)
    exact (not_lt_of_ge ((Nat.div_le_div_right hi).trans h.2.ge)) above
  exact ⟨i,lo,hi,exactAt,fun j left right ne dv => ne (only h left right dv)⟩

theorem jump_sum {F : ℕ → ℤ} (h : Crosses x y r)
    (one : ∀ i, x < i → i ≤ y → OrderTwo r (i:ℤ) →
      OrderTwo u (F i-F (i-1)))
    (more : ∀ j, x < j → j ≤ y → ¬ 2^r ∣ j →
      (2:ℤ)^(u+1) ∣ F j-F (j-1)) :
    OrderTwo u (F y-F x) := by
  obtain ⟨i,lo,hi,ord,alone⟩ := unique_peak h
  have span (a b : ℕ) (le : a ≤ b) (outside : x ≤ a) (stop : b ≤ y)
      (skip : i ≤ a ∨ b < i) : (2:ℤ)^(u+1) ∣ F b-F a := by
    induction b,le using Nat.le_induction with
    | base => simp
    | succ j ge ih =>
      have old := ih (by omega) (by omega)
      have next := more (j+1) (by omega) stop (alone _ (by omega) stop (by omega))
      simpa only [Nat.add_sub_cancel,sub_add_sub_cancel] using dvd_add next old
  have low := span x (i-1) (by omega) le_rfl (by omega) (by omega)
  have high := span i y hi (by omega) le_rfl (by omega)
  convert ((one i lo hi ord).add low).add high using 1
  ring

end Stripes.Stride
