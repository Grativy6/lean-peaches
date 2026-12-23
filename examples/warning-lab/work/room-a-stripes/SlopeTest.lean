import ValueCover

noncomputable section
namespace Stripes.Frequency
open Polynomial

variable {f : ℤ[X]} {m s t : ℕ}

/-- With all terms above the linear one invisible at m bits, the
    divided difference at any two inputs agrees with the one-step test. -/
theorem chord (high : ∀ i, 2 ≤ i → (2:ℤ)^m ∣ f.coeff i) (x y : ℤ) :
    ∃ r, f.eval x-f.eval y=(x-y)*r ∧ (2:ℤ)^m ∣ r-(f.eval 1-f.eval 0) := by
  have dv : C ((2:ℤ)^m) ∣ f-(C (f.coeff 0)+C (f.coeff 1)*X) := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    rw [coeff_sub,coeff_add,coeff_C,coeff_C_mul,coeff_X]
    rcases i with _|_|i
    · simp
    · simp
    · simpa using high (i+2) (by omega)
  obtain ⟨p,hp⟩ := dv
  obtain ⟨u,hu⟩ := sub_dvd_eval_sub x y p
  refine ⟨f.coeff 1+2^m*u,?_,?_⟩
  · have eval (z : ℤ) : f.eval z = (f.coeff 0+f.coeff 1*z)+2^m*p.eval z := by
      have eq := congrArg (Polynomial.eval z) hp
      rw [eval_sub,eval_add,eval_C,eval_mul,eval_C,eval_X,eval_mul,eval_C] at eq
      exact sub_eq_iff_eq_add'.mp eq
    rw [eval x,eval y]
    linear_combination (2:ℤ)^m*hu
  · have eq := congrArg (Polynomial.eval 1) hp
    rw [eval_sub,eval_add,eval_C,eval_mul,eval_C,eval_X,eval_mul,eval_C,mul_one,
        coeff_zero_eq_eval_zero] at eq
    refine ⟨u-p.eval 1,?_⟩
    linear_combination -eq

theorem linear_cover (high : ∀ i, 2 ≤ i → (2:ℤ)^m ∣ f.coeff i)
    (slope : OrderTwo s (f.eval 1 - f.eval 0)) (visible : s < m)
    {x y : ℕ} (hx : (2:ℤ)^t ∣ f.eval (x:ℤ)) (hy : (2:ℤ)^t ∣ f.eval (y:ℤ))
    (target : s ≤ t) : x ≡ y [MOD 2^(t-s)] := by
  obtain ⟨r,h,close⟩ := chord high (y:ℤ) (x:ℤ)
  have ord : OrderTwo s r := by
    simpa using slope.add (dvd_trans (pow_dvd_pow _ visible) close)
  have highDiff := dvd_sub hy hx
  rw [h,mul_comm] at highDiff
  rw [Nat.modEq_iff_dvd,Nat.cast_pow,Nat.cast_ofNat]
  apply ord.cancel_lower
  rwa [Nat.add_sub_of_le target]

theorem exclude_constant (high : ∀ i, 2 ≤ i → (2:ℤ)^m ∣ f.coeff i)
    (flat : (2:ℤ)^m ∣ f.eval 1 - f.eval 0) (bad : ¬(2:ℤ)^m ∣ f.eval 0)
    (x : ℕ) : ¬ (2:ℤ)^m ∣ f.eval (x:ℤ) := by
  intro h
  obtain ⟨r,eq,dv⟩ := chord high (x:ℤ) 0
  have d : (2:ℤ)^m ∣ r := by simpa using dvd_add dv flat
  have diff : (2:ℤ)^m ∣ f.eval (x:ℤ)-f.eval 0 := by rw [eq];exact dvd_mul_of_dvd_right d _
  exact bad (by simpa using dvd_sub h diff)

end Stripes.Frequency
