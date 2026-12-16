import Traces

/-! If two residues come from multiples of t and appear less than 2t
apart, they either coincide or are separated by exactly one step of t. -/
namespace LostDigits

def step (t q a b : ℕ) :=
  (a : ZMod q) + t = b ∨ (b : ZMod q) + t = a

theorem near {t : ℕ} {u v : ℕ} (uv : u < v) (w : v < u + 2*t) (p : t ∣ u) (s : t ∣ v) :
    v = u + t := by
  obtain ⟨n,e⟩ := Nat.dvd_sub s p
  have hn : n ≤ 1 := by
    by_contra! bad
    have ht : 2*t ≤ t*n := by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ bad
    omega
  interval_cases n <;> simp at e <;> omega

theorem short {q t a b x y : ℕ} (tq : t ∣ q) (ta : t ∣ a) (tb : t ∣ b)
    (h : x ≡ a [MOD q]) (g : y ≡ b [MOD q]) (l : x < y + 2*t) (r : y < x + 2*t) :
    a ≡ b [MOD q] ∨ step t q a b := by
  have sx := Nat.modEq_zero_iff_dvd.mp ((h.of_dvd tq).trans (Nat.modEq_zero_iff_dvd.mpr ta))
  have sy := Nat.modEq_zero_iff_dvd.mp ((g.of_dvd tq).trans (Nat.modEq_zero_iff_dvd.mpr tb))
  rcases lt_trichotomy x y with lt|eq|gt
  · right
    left
    rw [←Nat.cast_add,ZMod.natCast_eq_natCast_iff]
    exact (h.symm.add_right t).trans ((near lt r sx sy) ▸ g)
  · exact Or.inl (h.symm.trans (eq ▸ g : x ≡ b [MOD q]))
  right
  right
  rw [←Nat.cast_add,ZMod.natCast_eq_natCast_iff]
  exact (g.symm.add_right t).trans ((near gt l sy sx) ▸ h)

theorem no_small {t q : ℕ} (p : 0 < t) (big : 5*t ≤ q) :
    (t : ZMod q) ≠ 0 ∧ 3 * (t : ZMod q) ≠ 0 := by
  have ne (v : ℕ) (lo : 0 < v) (hi : v < q) : (v:ZMod q) ≠ 0 := by
    intro h
    have m := (ZMod.natCast_eq_natCast_iff v 0 q).mp (by simpa using h)
    exact lo.ne' (m.eq_of_lt_of_lt hi (by omega))
  refine ⟨ne t p (by omega),?_⟩
  simpa using ne (3*t) (by omega) (by omega)

theorem off_center {q t a b c : ℕ} (p : 0 < t) (big : 5*t ≤ q)
    (sum : a+b = 2*c) (pair : step t q a b) :
    ¬(a ≡ c [MOD q] ∨ step t q a c) := by
  have s : (a:ZMod q)+b = 2*c := by
    simpa using congrArg (fun v : ℕ => (v : ZMod q)) sum
  obtain ⟨one,three⟩ := no_small p big
  rintro (eq|h)
  · have h := (ZMod.natCast_eq_natCast_iff ..).mpr eq
    apply one
    rcases pair with g|g
    · linear_combination s + g - 2*h
    · linear_combination -s + g + 2*h
  rcases pair with g|g <;> rcases h with h|h
  · apply one; linear_combination -s - g + 2*h
  · apply three; linear_combination s + g + 2*h
  · apply three; linear_combination -s + g + 2*h
  · apply one; linear_combination s - g + 2*h

theorem incompatible {q t m : ℕ} (p : 0 < t) (big : 5*t ≤ q)
    (outer : step t q (4*m) 0) (inner : step t q m (3*m)) : False := by
  obtain ⟨one,three⟩ := no_small p big
  unfold step at outer inner
  push_cast at outer inner
  rcases outer with a|a <;> rcases inner with b|b
  · apply three; linear_combination a + 2*b
  · apply one; linear_combination -a + 2*b
  · apply one; linear_combination -a + 2*b
  · apply three; linear_combination a + 2*b
end LostDigits
