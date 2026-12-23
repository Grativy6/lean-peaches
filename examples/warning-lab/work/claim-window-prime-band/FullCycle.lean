import FiniteRim

namespace Window.PrimeBand
open Window.K Window.Warning Window.Growing

-- Distinct powers until the end of one Fermat period.
def Full (p : ℕ) := ∀ d, 0<d → d < p-1 → ¬2^d ≡ 1 [MOD p]

variable {p s k b d r i : ℕ}

theorem subtract_power (odd : Odd p) (le : d≤r) (h : 2^d ≡ 2^r [MOD p]) :
    2^(r-d) ≡ 1 [MOD p] := by
  apply Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_two_left.mpr odd).symm.pow_right d).gcd_eq_one
  rwa [←pow_add,Nat.add_sub_of_le le,mul_one,Nat.ModEq.comm]

theorem distinct (odd : Odd p) (full : Full p) (small : r < p-1) (lo : d < p-1) :
    2^r ≡ 2^d [MOD p] ↔ r=d := by
  refine ⟨?_,fun e => e ▸ Nat.ModEq.refl _⟩
  intro h
  rcases lt_trichotomy r d with lt|e|lt
  · exact (full _ (by omega) (by omega) (subtract_power odd lt.le h)).elim
  · exact e
  · exact (full _ (by omega) (by omega) (subtract_power odd lt.le h.symm)).elim

theorem quick_return (prime : Nat.Prime p) (odd : Odd p) (short : ¬Full p) :
    ∃ d, 0<d ∧ 2*d≤p-1 ∧ 2^d ≡ 1 [MOD p] := by
  unfold Full at short
  push Not at short
  obtain ⟨j,pos,lo,eq⟩ := short
  by_cases u : 2*j≤p-1
  · exact ⟨j,pos,u,eq⟩
  · exact ⟨p-1-j,by omega,by omega,subtract_power odd lo.le (eq.trans (cycle_length prime odd).symm)⟩

theorem short_accepts (prime : Nat.Prime p) (odd : Odd p) (short : ¬Full p)
    (near : p≤2*k+3) (b : ℕ) : Attainable k p b := by
  obtain ⟨d,l,u,r⟩ := quick_return prime odd short
  exact complete_residues r l (by omega) b

theorem reduce_exponent (prime : Nat.Prime p) (odd : Odd p) (b : ℕ) :
    2^b ≡ 2^(b%(p-1)) [MOD p] :=
  same_cycle (cycle_length prime odd) (Nat.mod_modEq b _).symm

theorem full_test (prime : Nat.Prime p) (odd : Odd p) (fit : k+s+1=p)
    (full : Full p) (back : b%(p-1)+i=p-1) (pos : 0 < i) (high : i < s) :
    Attainable k p b ↔ ∃ j < s, p∣(entry s i j).natAbs := by
  have h := reduce_exponent prime odd b
  have align : 2^(b+i) ≡ 1 [MOD p] := by
    rw [pow_add]
    apply (h.mul_right _).trans
    rw [←pow_add,back]
    exact cycle_length prime odd
  rw [test prime odd fit align,or_iff_right]
  rintro ⟨r,le,e⟩
  have g := (distinct odd full (by omega : r < p-1) (by omega : b%(p-1)<p-1)).mp (e.trans h)
  omega

theorem all_except (prime : Nat.Prime p) (odd : Odd p) (fit : k+s+1=p)
    (near : p≤2*k+3) (b : ℕ) :
    Attainable k p b ↔ ¬Full p ∨ b%(p-1)≤k ∨
      ∃ j < s, p∣(entry s (p-1-b%(p-1)) j).natAbs := by
  by_cases full : Full p
  · rw [or_iff_right (not_not.mpr full)]
    by_cases low : b%(p-1)≤k
    · exact iff_of_true ⟨b%(p-1),by rw [saturated _ _ low];exact (reduce_exponent prime odd b).symm⟩
        (Or.inl low)
    · rw [or_iff_right low]
      have u := Nat.mod_lt b (by have := prime.two_le;omega : 0<p-1)
      exact full_test prime odd fit full (by omega) (by omega) (by omega)
  · exact iff_of_true (short_accepts prime odd full near b) (Or.inl full)

theorem large_prime (prime : Nat.Prime p) (odd : Odd p) (fit : k+s+1=p)
    (near : p≤2*k+3) (large : 2^(s-1)*(2^(s-2)+1)≤p) (b : ℕ) :
    Attainable k p b ↔ ¬Full p ∨ b%(p-1)≤k := by
  rw [all_except prime odd fit near]
  refine ⟨?_,fun t => t.imp_right Or.inl⟩
  rintro (h|h|⟨j,lt,h⟩)
  · exact Or.inl h
  · exact Or.inr h
  · right
    by_contra! big
    have u := Nat.mod_lt b (by have := prime.two_le;omega : 0<p-1)
    exact large.not_gt (prime_cap (by omega) (by omega) lt h)

end Window.PrimeBand
