import BitChange

/- Clear all the denominators, but allow any finite set of indices
   containing J and excluding A. No convergence assumption is needed. -/
namespace Stripes.Lift
open Finset

def J (r : ℕ) := 2^r
def L (r : ℕ) := J r+r
def A (r : ℕ) := 2^L r+J r

theorem J_pos (r : ℕ) : 0 < J r := Nat.two_pow_pos _
theorem r_lt_L (r : ℕ) : r < L r := by unfold L; have := J_pos r; omega
theorem J_lt_A (r : ℕ) : J r < A r := by unfold A; have := Nat.two_pow_pos (L r); omega
theorem J_lt_high (r : ℕ) : J r < 2^L r := Nat.pow_lt_pow_right (by decide) (r_lt_L r)

theorem pole_order (r : ℕ) : OrderTwo r (A r) := by
  rw [A,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,add_comm,J,Nat.cast_pow,Nat.cast_ofNat]
  exact (OrderTwo.pow r).add (pow_dvd_pow _ (r_lt_L r))

theorem log_bound {i : ℕ} (pos : 0 < i) : 2 * Nat.log 2 i ≤ i :=
  (Nat.mul_le_pow (by decide : 2 ≠ 1) _).trans (Nat.pow_log_le_self 2 pos.ne')

/-- Of positive i below the first power of two exceeding i, the
    remainder of A can only be 0, J, or A. Hence a different i cannot
    give a denominator with more than floor(log₂ i) binary factors. -/
theorem other_order {r i u : ℕ} (pos : 0 < i) (diff : i ≠ J r)
    (outside : i ≠ A r) (h : OrderTwo u ((A r:ℤ)-i)) : u ≤ Nat.log 2 i := by
  by_contra! more
  have lo : i < 2^u := Nat.lt_pow_of_log_lt (by decide) more
  have eq : i ≡ A r [MOD 2^u] := Nat.modEq_iff_dvd.mpr (by
    rw [Nat.cast_pow,Nat.cast_ofNat];exact h.lower)
  by_cases small : u ≤ r
  · have hA : 2^u ∣ A r := dvd_add (pow_dvd_pow _ (small.trans (r_lt_L r).le))
      (pow_dvd_pow _ small)
    have dv := Nat.modEq_zero_iff_dvd.mp (eq.trans (Nat.modEq_zero_iff_dvd.mpr hA))
    exact (Nat.not_le_of_lt lo) (Nat.le_of_dvd pos dv)
  by_cases mid : u ≤ L r
  · have hA : A r ≡ J r [MOD 2^u] := by
      simpa [A] using (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 mid)).add_right (J r)
    exact diff ((eq.trans hA).eq_of_lt_of_lt lo (Nat.pow_lt_pow_right (by decide) (by omega : r<u)))
  · apply outside
    apply eq.eq_of_lt_of_lt lo
    have lt : 2^(L r+1) ≤ 2^u := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at lt
    unfold A
    have := J_lt_high r
    omega

def den (r : ℕ) (s : Finset ℕ) (i : ℕ) : ℤ :=
  ∏ j ∈ s.erase i, ((A r:ℤ)-j)

def regular (r : ℕ) (s : Finset ℕ) (k : ℕ) : ℤ :=
  ∑ i ∈ s, w k i * den r s i

theorem den_ne {r : ℕ} {s : Finset ℕ} (avoid : A r ∉ s) (i : ℕ) : den r s i ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro j hj
  have diff : j ≠ A r := by
    intro bad
    exact avoid (bad ▸ (mem_erase.mp hj).2)
  omega

theorem base_product {r : ℕ} {s : Finset ℕ} (has : J r ∈ s) :
    (∏ i ∈ s, ((A r:ℤ)-i)) = (2:ℤ)^L r * den r s (J r) := by
  rw [← mul_prod_erase s (fun i => (A r:ℤ)-i) has]
  simp only [A,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,add_sub_cancel_right,den]

theorem exchange {r i : ℕ} {s : Finset ℕ} (has : J r ∈ s) (hi : i ∈ s) :
    ((A r:ℤ)-i) * den r s i = (2:ℤ)^L r * den r s (J r) := by
  rw [← base_product has]
  exact mul_prod_erase s (fun j : ℕ => (A r:ℤ)-j) hi

/-- Every ordinary positive pole has at least n + L + t factors of two.
    The same estimate applies to a weight and to its change. -/
theorem ordinary {r t i n : ℕ} {s : Finset ℕ} (has : J r ∈ s) (avoid : A r ∉ s)
    (ord : OrderTwo t (den r s (J r))) (hi : i ∈ s) (pos : 0 < i) (diff : i ≠ J r)
    {z : ℤ} (weight : (2:ℤ)^(n+i-Nat.log 2 i) ∣ z) :
    (2:ℤ)^(t+L r+n) ∣ z * den r s i := by
  have out : i ≠ A r := by intro bad;exact avoid (bad ▸ hi)
  obtain ⟨u,h⟩ := OrderTwo.exists_of_ne (show (A r:ℤ)-i ≠ 0 by omega)
  have le := other_order pos diff out h
  have log := log_bound pos
  apply h.cancel_lower
  rw [mul_left_comm,exchange has hi]
  apply dvd_trans _ (mul_dvd_mul weight ((OrderTwo.pow _).mul ord).lower)
  rw [← pow_add]
  exact pow_dvd_pow _ (by omega)

end Stripes.Lift
