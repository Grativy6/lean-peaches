import SeedFloor

noncomputable section
namespace Stripes.Run
open Center Moments Finset

/-- Addresses with an initial (most significant) run of ones and
    one additional bit at position one. The smallest is 10. -/
structure Shape (a n p : ℕ) : Prop where
  gap : 3 ≤ p
  length : p < n
  form : a+2^p=2^n+2

variable {a n p j t k b e : ℕ}

theorem of_order {x : ℤ} (ord : OrderTwo e x) : Exact (x:ℚ) e :=
  visible (high_int.mpr ord.lower) (by
    rw [show (e:ℤ)+1=((e+1:ℕ):ℤ) by simp,high_int]
    exact ord.upper)

theorem Shape.size (g : Shape a n p) :
    2^p+2 ≤ a ∧ a < 2^n ∧ 10 ≤ a := by
  have min := Nat.pow_le_pow_right (by decide : 0<2) g.gap
  have twice := Nat.pow_le_pow_right (by decide : 0<2) g.length
  rw [pow_succ] at twice
  have := g.form
  omega

theorem Shape.two (g : Shape a n p) : Exact ((a:ℚ)-2) p := by
  have eq : (a:ℤ)-2= -2^p+(2:ℤ)^n := by
    have := congrArg (Nat.cast : ℕ → ℤ) g.form
    push_cast at this
    omega
  have ord : OrderTwo p ((a:ℤ)-2) := by
    rw [eq]
    exact (OrderTwo.pow p).neg.add (pow_dvd_pow _ g.length)
  simpa using of_order ord

theorem Shape.zero (g : Shape a n p) : Exact (a:ℚ) 1 := by
  have bit : Exact (2:ℚ) 1 := by simpa using of_order (OrderTwo.pow 1)
  have gap := g.gap
  simpa using bit.add (g.two.high.of_le (by omega))

/-- The short remainders of a are either two, the full address, or
    in the upper half of their period. -/
theorem Shape.other (g : Shape a n p) (pos : 0 < j) (diff : j ≠ 2)
    (out : j ≠ a) (ord : OrderTwo t ((a:ℤ)-j)) : t ≤ Nat.log 2 j + 1 := by
  by_contra! high
  have small : j < 2^(t-1) := Nat.lt_pow_of_log_lt (by decide) (by omega)
  have full : j < 2^t := Nat.lt_pow_of_log_lt (by decide) (by omega)
  have eq : j ≡ a [MOD 2^t] := Nat.modEq_iff_dvd.mpr (by
    rw [Nat.cast_pow,Nat.cast_ofNat];exact ord.lower)
  by_cases late : n ≤ t
  · exact out (eq.eq_of_lt_of_lt full (g.size.2.1.trans_le
      (Nat.pow_le_pow_right (by decide) late)))
  have joined : j+2^p ≡ 2 [MOD 2^t] := by
    have h := eq.add_right (2^p)
    rw [g.form] at h
    exact h.trans (by simpa using (Nat.modEq_zero_iff_dvd.mpr
      (pow_dvd_pow 2 (by omega : t ≤ n))).add_right 2)
  by_cases first : t ≤ p
  · have same : j ≡ 2 [MOD 2^t] := by
      have off := (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 first)).add_left j
      exact (by simpa using off.symm : j ≡ j+2^p [MOD 2^t]).trans joined
    exact diff (same.eq_of_lt_of_lt full (Nat.pow_lt_pow_right (by decide : 1<2) (by omega : 1<t)))
  have head := Nat.pow_le_pow_right (by decide : 0<2) (by omega : p ≤ t-1)
  have up := Nat.pow_le_pow_right (by decide : 0<2) g.gap
  have taller : 2^t=2^(t-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ t)]
  have := joined.eq_of_lt_of_lt (by omega) (by omega)
  omega

theorem Shape.difference (g : Shape a n p) (pos : 0 < j) (diff : j ≠ 2) (out : j ≠ a) :
    ∃ t : ℕ, t ≤ Nat.log 2 j+1 ∧ Exact ((a:ℚ)-j) t := by
  obtain ⟨t,ord⟩ := OrderTwo.exists_of_ne (show (a:ℤ)-j≠0 by omega)
  exact ⟨t,g.other pos diff out ord,by simpa using of_order ord⟩

theorem Shape.other_change (g : Shape a n p) (le : b ≤ k) (dv : 2^e ∣ k-b)
    (diff : j ≠ 2) (out : j ≠ a) :
    High (((w k j:ℚ)-w b j)/((a:ℚ)-j)) ((e:ℤ)+1-p+1) := by
  by_cases z : j=0
  · simp [z,w,High]
  obtain ⟨t,cap,ord⟩ := g.difference (by omega) diff out
  have := Lift.log_bound (by omega : 0 < j)
  have gap := g.gap
  exact ((weight_diff le dv j).div ord).of_le (by omega)

theorem Shape.other_second (g : Shape a n p) (le : j ≤ k)
    (diff : j ≠ 2) (out : j ≠ a) :
    High ((w k j:ℚ)/((a:ℚ)-j)^2) (-2) := by
  by_cases z : j=0
  · subst j
    rw [Nat.cast_zero,sub_zero]
    exact ((weight le).div g.zero.sq).high.of_le (by omega)
  obtain ⟨t,cap,ord⟩ := g.difference (by omega) diff out
  have := Lift.log_bound (by omega : 0 < j)
  exact ((weight le).div ord.sq).high.of_le (by omega)

end Stripes.Run
