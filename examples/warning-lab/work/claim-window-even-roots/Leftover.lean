import SquareFit
namespace Window.EvenRoot
open Finset Window.Turn

def delta (m i : ℕ) := D m^2*coeff (2*m) i - conv (coeffRoot m) i
def R (m : ℕ) := form (2*m) (delta m)

theorem residual_value (m : ℕ) (x : ℤ) :
    R m x = D m^2 * poly (2*m) x - H m x^2 := by
  rw [R,poly,square_form,form,form,form,mul_sum,←sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [delta];ring

theorem vanishes {m i : ℕ} (h : i ≤ m) : delta m i=0 := by
  rw [delta,fixed_product _ _ h,sub_self]

theorem nonzero {m : ℕ} (p : 0<m) :
    ∃ i, m < i ∧ i ≤ 2*m ∧ delta m i≠0 := by
  by_contra! no
  apply not_a_square (by omega : 0<2*m) (positive_scale m) (H m)
  intro n
  apply sub_eq_zero.mp
  rw [←residual_value,R,form]
  apply sum_eq_zero
  intro i hi
  have e : delta m i=0 := by
    rcases le_or_gt i m with l|l
    · exact vanishes l
    · exact no i l (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [e,zero_mul]

-- Compute the first place the approximation cannot match.
def skip (m : ℕ) :=
  ((List.range (2*m+1)).find? (fun i => delta m i != 0)).getD 0

theorem skip_spec {m : ℕ} (p : 0<m) :
    m < skip m ∧ skip m≤2*m ∧ delta m (skip m)≠0 ∧
      ∀ i<skip m, delta m i=0 := by
  unfold skip
  cases h : (List.range (2*m+1)).find? (fun i => delta m i != 0) with
  | none =>
    obtain ⟨i,_,l,u⟩ := nonzero p
    have v := List.find?_eq_none.mp h i (List.mem_range.mpr (by omega))
    exact (v (bne_iff_ne.mpr u)).elim
  | some i =>
    rw [List.find?_range_eq_some,List.mem_range,bne_iff_ne] at h
    have l : m < i := lt_of_not_ge fun e => h.1 (vanishes e)
    exact ⟨l,Nat.le_of_lt_succ h.2.1,h.1,fun j a => by simpa using h.2.2 j a⟩

theorem first_error {m : ℕ} (p : 0<m) : delta m (skip m)≠0 :=
  (skip_spec p).2.2.1

end Window.EvenRoot
