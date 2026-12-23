import StripeCongruence

namespace Stripes

/-- Exact order of an integer. This predicate is false at zero for every e. -/
structure OrderTwo (e : ℕ) (z : ℤ) : Prop where
  lower : (2:ℤ)^e ∣ z
  upper : ¬(2:ℤ)^(e+1) ∣ z

namespace OrderTwo
variable {e f : ℕ} {x y : ℤ}

theorem unit (h : ¬2 ∣ x) : OrderTwo 0 x :=
  ⟨by simp,by simpa using h⟩

theorem pow (n : ℕ) : OrderTwo n ((2:ℤ)^n) := by
  refine ⟨dvd_refl _,?_⟩
  rw [pow_succ]
  intro h
  have dv : (2:ℤ) ∣ 1 := (mul_dvd_mul_iff_left (by simp : (2:ℤ)^n ≠ 0)).mp (by simpa using h)
  exact absurd dv (by decide)

theorem factors (h : OrderTwo e x) : ∃ z, x = (2:ℤ)^e*z ∧ ¬2 ∣ z := by
  obtain ⟨z,hz⟩ := h.lower
  refine ⟨z,hz,fun even => h.upper ?_⟩
  rw [hz,pow_succ]
  exact mul_dvd_mul (dvd_refl _) even

theorem scaled (n : ℕ) (h : ¬2 ∣ x) : OrderTwo n (2^n*x) := by
  refine ⟨dvd_mul_right _ _,?_⟩
  rw [pow_succ,mul_dvd_mul_iff_left (by simp : (2:ℤ)^n ≠ 0)]
  exact h

theorem mul (hx : OrderTwo e x) (hy : OrderTwo f y) : OrderTwo (e+f) (x*y) := by
  obtain ⟨a,A,ha⟩ := hx.factors
  obtain ⟨b,B,hb⟩ := hy.factors
  rw [A,B,mul_mul_mul_comm,← pow_add]
  exact scaled _ (fun dvd => (Int.prime_two.dvd_or_dvd dvd).elim ha hb)

theorem add (hx : OrderTwo e x) (hy : (2:ℤ)^(e+1) ∣ y) : OrderTwo e (x+y) :=
  ⟨dvd_add hx.lower (dvd_trans (pow_dvd_pow _ (by omega)) hy),fun h => hx.upper ((dvd_add_left hy).mp h)⟩

theorem ne_zero (h : OrderTwo e x) : x ≠ 0 := fun eq => h.upper (by rw [eq]; simp)

theorem le (h : OrderTwo e x) (hy : (2:ℤ)^f ∣ x) : f ≤ e := by
  by_contra! bad
  exact h.upper (dvd_trans (pow_dvd_pow _ bad) hy)

theorem unique (hx : OrderTwo e x) (hy : OrderTwo f x) : e = f :=
  le_antisymm (hy.le hx.lower) (hx.le hy.lower)

theorem exists_of_ne (h : x ≠ 0) : ∃ e, OrderTwo e x := by
  obtain ⟨n,a,odd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr h) 2 (by decide)
  refine ⟨n,?_⟩
  constructor
  · rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow,eq]
    exact dvd_mul_right _ _
  · rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow,eq]
    change ¬ 2^(n+1) ∣ 2^n*a
    rw [pow_succ,mul_dvd_mul_iff_left (by simp : (2:ℕ)^n ≠ 0)]
    exact odd

theorem cancel (hx : OrderTwo e x) (hxy : OrderTwo (e+f) (x*y)) : OrderTwo f y := by
  obtain ⟨g,h⟩ := exists_of_ne (show y ≠ 0 by intro bad;exact hxy.ne_zero (by simp [bad]))
  have eq := hxy.unique (hx.mul h)
  rwa [show f=g by omega]

theorem cancel_lower (hx : OrderTwo e x) (hxy : (2:ℤ)^(e+f) ∣ x*y) : (2:ℤ)^f ∣ y := by
  by_cases z : y=0
  · simp [z]
  obtain ⟨g,h⟩ := exists_of_ne z
  have le := (hx.mul h).le hxy
  exact dvd_trans (pow_dvd_pow _ (by omega)) h.lower

theorem neg (hx : OrderTwo e x) : OrderTwo e (-x) :=
  ⟨dvd_neg.mpr hx.lower,fun h => hx.upper (dvd_neg.mp h)⟩

theorem signed_pow (n : ℕ) : OrderTwo n ((-2:ℤ)^n) := by
  rw [show (-2:ℤ) = 2*(-1) by decide,mul_pow]
  exact scaled _ (fun h => absurd (Int.prime_two.dvd_of_dvd_pow h) (by decide))

end OrderTwo
end Stripes
