import TwoPart
namespace Window.Scale
open Finset Window.Turn Window.EvenRoot

def cross (f g : ℕ → ℤ) (i : ℕ) :=
  ∑ j ∈ range (i+1), f (i-j)*g j

theorem cross_symm (f g : ℕ → ℤ) (i : ℕ) : cross f g i=cross g f i := by
  rw [cross,cross,←sum_range_reflect _ (i+1)]
  apply sum_congr rfl
  intro j jt
  rw [Nat.add_sub_cancel,Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp jt)),mul_comm]

theorem self_cross (f : ℕ → ℤ) (i : ℕ) : cross f f i=conv f i := by
  rw [cross,conv]
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

theorem new_factor (f : ℕ → ℤ) (k t i : ℕ) :
    cross f (falling k (t+1)) (i+1) =
    cross f (falling k t) (i+1) + offset k t*cross f (falling k t) i := by
  rw [cross,cross,cross,sum_range_succ',sum_range_succ' (fun j => f (i+1-j)*falling k t j)]
  simp only [first_falling,Nat.add_sub_add_right,falling,mul_add,
    sum_add_distrib,mul_sum]
  rw [add_right_comm]
  congr 2
  funext x
  exact mul_left_comm _ _ _

theorem no_factors (f : ℕ → ℤ) (k i : ℕ) : cross f (falling k 0) i=f i := by
  rw [cross,sum_range_succ']
  simp [falling]

-- The second half of the offsets is a translate of the first by -2m.
-- This shift is invisible modulo four when m is even.
theorem duplicate {m : ℕ} (even : m%2=0) (t i : ℕ) :
    4 ∣ falling (2*m) (m+t) i-cross (falling (2*m) m) (falling (2*m) t) i := by
  induction t generalizing i with
  | zero => rw [no_factors];simp
  | succ t ih =>
    cases i with
    | zero => simp [cross,first_falling]
    | succ i =>
      have step : 4 ∣ offset (2*m) (m+t)-offset (2*m) t := by
        unfold offset
        push_cast
        omega
      rw [←Nat.add_assoc,falling,new_factor]
      obtain ⟨a,ha⟩ := ih (i+1)
      obtain ⟨b,hb⟩ := ih i
      obtain ⟨c,hc⟩ := step
      refine ⟨a+offset (2*m) t*b+falling (2*m) (m+t) i*c,?_⟩
      linear_combination ha + offset (2*m) t * hb + falling (2*m) (m+t) i * hc

theorem lower_terms (m i : ℕ) :
    4 ∣ coeff (2*m) i - falling (2*m) (2*m) i := by
  unfold coeff
  cases i with
  | zero => simp [first_term,first_falling]
  | succ i =>
    generalize k : 2*m=j
    cases j with
    | zero => simp [terms,falling]
    | succ j =>
      rw [terms,add_sub_cancel_left]
      exact dvd_mul_of_dvd_left (by omega : (4:ℤ) ∣ 2*((j:ℤ)+1)) _

theorem template {m : ℕ} (even : m%2=0) (i : ℕ) :
    4 ∣ coeff (2*m) i-conv (falling (2*m) m) i := by
  have h := duplicate even m i
  rw [self_cross,←two_mul m] at h
  have := lower_terms m i
  omega

end Window.Scale
