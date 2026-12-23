import MirrorLaw

noncomputable section
namespace Stripes.Mirror
open Polynomial

variable {u k n e : ℕ}

theorem factor_price (i : ℕ) (below : i < 2^u+k%2^u)
    (middle : k%2^(u+1)=2^u+k%2^u) :
    ¬ (2:ℤ)^(u+1) ∣ (k:ℤ)-i := by
  intro dv
  have rem : i ≡ k [MOD 2^(u+1)] := Nat.modEq_iff_dvd.mpr (by simpa using dv)
  unfold Nat.ModEq at rem
  have low := Nat.mod_lt k (Nat.two_pow_pos u)
  rw [middle,Nat.mod_eq_of_lt (by rw [pow_succ];omega : i < 2^(u+1))] at rem
  omega

/-- If every factor has order at most u, removing one factor can
    cost at most u. The whole derivative satisfies the same bound. -/
theorem derivative_price (cap : ∀ i ≤ n, ¬(2:ℤ)^(u+1) ∣ (k:ℤ)-i)
    (paid : (2:ℤ)^e ∣ (base n).eval (k:ℤ)) :
    (2:ℤ)^e ∣ 2^u*(derivative (base n)).eval (k:ℤ) := by
  induction n generalizing e with
  | zero =>
    simp only [base,derivative_X,eval_one,mul_one,eval_X] at *
    have hi : e ≤ u := by
      by_contra! bad
      exact cap 0 le_rfl (by simpa using dvd_trans (pow_dvd_pow _ bad) paid)
    exact pow_dvd_pow _ hi
  | succ n ih =>
    have restriction := cap (n+1) le_rfl
    rw [Nat.cast_succ] at restriction
    obtain ⟨v,ord⟩ := OrderTwo.exists_of_ne
      (show (k:ℤ)-((n:ℤ)+1) ≠ 0 by intro z;exact restriction (by simp [z]))
    have hi : v ≤ u := by
      by_contra! lt
      exact restriction (dvd_trans (pow_dvd_pow _ lt) ord.lower)
    rw [base,eval_mul,eval_sub,eval_X,eval_C] at paid
    have reduced : (2:ℤ)^(e-v) ∣ (base n).eval (k:ℤ) := by
      by_cases small : e < v
      · simp [Nat.sub_eq_zero_of_le small.le]
      apply ord.cancel_lower
      rwa [show v+(e-v)=e by omega]
    have part := ih (fun i le => cap i (by omega)) reduced
    rw [base,derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,
        eval_add,eval_mul,eval_sub,eval_X,eval_C,mul_add,mul_left_comm (2^u) ((k:ℤ)-_)]
    apply dvd_add
    · apply dvd_trans _ (mul_dvd_mul (dvd_refl ((2:ℤ)^u)) reduced)
      rw [← pow_add]
      exact pow_dvd_pow _ (by omega)
    · apply dvd_trans _ (mul_dvd_mul ord.lower part)
      rw [← pow_add]
      exact pow_dvd_pow _ (by omega)

theorem correction (cap : ∀ i ≤ n, ¬(2:ℤ)^(u+1) ∣ (k:ℤ)-i)
    (paid : (2:ℤ)^e ∣ (base n).eval (k:ℤ)) :
    (n.factorial:ℤ)*(2:ℤ)^(e+(n+1)) ∣ 2^u*((-1:ℤ)^(n+1)*(regularPoly n (n+1) n).eval ((n:ℤ)-k) -
      (regularPoly n (n+1) n).eval (k:ℤ)) := by
  have h := congrArg (eval (k:ℤ)) (complement n)
  rw [eval_C_mul,eval_comp,eval_sub,eval_C,eval_X,eval_add,eval_C_mul] at h
  rw [h,add_sub_cancel_left,pow_add]
  have two : (2:ℤ)^(n+1) ∣ (-2:ℤ)^(n+1) := (OrderTwo.signed_pow (n+1)).lower
  convert mul_dvd_mul (dvd_refl (n.factorial:ℤ))
    (mul_dvd_mul (derivative_price cap paid) two) using 1
  ring

end Stripes.Mirror
