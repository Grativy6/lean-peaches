import Price
namespace Window.Difference
open Window.K Window.Warning Window.Cover Finset

-- Forward differences in the row index with stride q, order j.
def diff (q k n : ℕ) : ℕ → ℤ
  | 0 => ways n k
  | j+1 => diff q k (n+q) j - diff q k n j

theorem shift (q k n j : ℕ) :
    diff q (k+1) (n+1) j - diff q (k+1) n j = diff q k n j := by
  induction j generalizing n with
  | zero => simp [diff,ways]
  | succ j ih =>
    rw [diff,diff,diff,Nat.succ_add]
    linear_combination ih (n+q) - ih n

theorem sum_shift (q k n j a : ℕ) :
    diff q (k+1) (n+a) j - diff q (k+1) n j =
      ∑ i ∈ range a, diff q k (n+i) j := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ,←Nat.add_assoc]
    linear_combination ih + shift q k (n+a) j

theorem sum_indices (q : ℕ) :
    2 * (∑ i ∈ range q, (i:ℤ)) = (q:ℤ)*(q-1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ]
    push_cast
    linear_combination ih

-- Two copies keep every expression integral even when q is even.
theorem penultimate (q n j : ℕ) :
    2 * diff q (j+1) n j =
      (q:ℤ)^j * (2*(n+1) + j*(q-1)) := by
  induction j generalizing n with
  | zero => simp [diff,one_count]
  | succ j ih =>
    rw [diff,sum_shift q (j+1) n j q,Finset.mul_sum]
    simp_rw [ih]
    push_cast
    have eq (i : ℕ) : (2:ℤ)*((n+i:ℤ)+1) + j*(q-1) =
        (2*(n+1)+j*(q-1)) + 2*i := by ring
    simp_rw [eq]
    rw [← Finset.mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← Finset.mul_sum,sum_indices]
    ring

theorem last (q n j : ℕ) :
    diff q (j+1) n (j+1) = (q:ℤ)^(j+1) := by
  rw [diff]
  apply mul_left_cancel₀ (by decide : (2:ℤ)≠0)
  rw [mul_sub,penultimate,penultimate]
  push_cast
  ring

theorem all_differences {q k r b : ℕ}
    (h : ∀ t : ℕ, 2^b ∣ ways (r+q*t) k) (t j : ℕ) :
    (2:ℤ)^b ∣ diff q k (r+q*t) j := by
  induction j generalizing t with
  | zero => rw [diff];exact_mod_cast h t
  | succ j ih =>
    rw [diff, Nat.add_assoc r,←Nat.mul_succ]
    exact dvd_sub (ih _) (ih _)

theorem two_constraints {k d r b : ℕ} (pos : 1≤k)
    (h : ∀ t : ℕ, 2^b ∣ ways (r+2^d*t) k) :
    b ≤ d*k ∧ (2:ℤ)^(b+1) ∣
      (2:ℤ)^(d*(k-1)) * (2*((r:ℤ)+1)+(k-1:ℤ)*(2^d-1)) := by
  cases k with
  | zero => omega
  | succ j =>
    have f (i : ℕ) := all_differences h 0 i
    simp only [Nat.mul_zero,Nat.add_zero] at f
    have u := f (j+1)
    rw [last,Nat.cast_pow,Nat.cast_ofNat,←pow_mul] at u
    refine ⟨(Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp (by exact_mod_cast u),?_⟩
    have g := mul_dvd_mul_left (2:ℤ) (f j)
    rw [penultimate,Nat.cast_pow,Nat.cast_ofNat,←pow_mul,←pow_succ'] at g
    rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    exact g

theorem forced {k d r b : ℕ} (h : Forces (Slice k b 0) d r) :
    ∀ t : ℕ, 2^b ∣ ways (r+2^d*t) k := by
  intro t
  have e := h (r+2^d*t) (Nat.add_mul_mod_self_left _ _ _).symm
  exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.symm e)

end Window.Difference
