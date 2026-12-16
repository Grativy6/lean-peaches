import SixSteps

/-! At four or more visits the exceptional design always agrees with
one of the two ordered designs on every prime-valued reading. -/
namespace BinarySlices
open Finset

theorem four_residues (n : ℕ) :
    2^n % 15 = 1 ∨ 2^n % 15 = 2 ∨ 2^n % 15 = 4 ∨ 2^n % 15 = 8 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ,Nat.mul_mod]
    rcases ih with h|h|h|h <;> rw [h] <;> decide

theorem at_least_one (n : ℕ) (lo : 2 ≤ n) :
    ¬Nat.Prime (2^(n+1)+1) ∨ ¬Nat.Prime (3*2^n+1) := by
  have large : 4 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide : 0 < 2) lo
  have h := four_residues n
  rw [pow_succ]
  by_cases small : 3 ∣ 2^n*2+1
  · exact .inl (composite (by omega) (by decide) small)
  by_cases mid : 5 ∣ 2^n*2+1
  · exact .inl (composite (by omega) (by decide) mid)
  exact .inr (composite (p:=5) (by omega) (by decide) (by omega))

theorem left_full (n : ℕ) (lo : 2 ≤ n) :
    primeView (spectrum (twice n) (range (n+2))) = primeView (grid (ceiling n)) ↔
    ¬Nat.Prime (3*2^n+1) := by
  have diff : ceiling n - 2^n = 3*2^n+1 := by
    rw [ceiling,pow_add];norm_num;omega
  rw [quarter]
  constructor
  · intro e pr
    have m : 3*2^n+1 ∈ primeView (grid (ceiling n)) := by
      exact ⟨pr,on_grid (by omega)⟩
    rw [←e] at m
    exact (mem_sdiff.mp m.2).2 (by rw [diff];simp)
  intro np
  exact lost_pair (not_power lo) (by rwa [diff])

theorem same_as_one (n : ℕ) (lo : 2 ≤ n) :
    primeView (spectrum edge (range (n+2))) =
      primeView (spectrum (bumped (n+1) 2) (range (n+2))) ∨
    primeView (spectrum edge (range (n+2))) =
      primeView (spectrum (twice n) (range (n+2))) := by
  rcases at_least_one n lo with a|b
  · exact .inl ((prime_switch (n+1) (by omega)).mpr a)
  exact .inr ((outer_primes (by omega : 2 ≤ n+2)).trans ((left_full n lo).mpr b).symm)

theorem twice_dom (n : ℕ) : dominates (twice n) (range (n+2)) 1 := by
  intro i hi
  have bound : i ≤ n+1 := Nat.le_of_lt_succ (mem_range.mp hi)
  have high (j : ℕ) (h : j ∈ range (n+1)) : twice n j < twice n (n+1) := by
    have le : twice n j ≤ mass (twice n) (range (n+1)) :=
      single_le_sum (f:=twice n) (fun k _ => twice_non n k) h
    rw [twice_top]
    rw [first_total] at le
    linarith
  have sub : smaller (twice n) (range (n+2)) i ⊆ range (n+1) := by
    intro j hj
    obtain ⟨mem,sm⟩ := mem_filter.mp hj
    have b := mem_range.mp mem
    by_contra bad
    rw [mem_range] at bad
    rw [show j = n+1 by omega] at sm
    rcases lt_or_eq_of_le bound with h|h
    · exact (high i (mem_range.mpr h)).not_ge sm.le
    exact sm.ne (congrArg _ h.symm)
  rcases lt_or_eq_of_le bound with h|h
  · have e : smaller (twice n) (range (n+2)) i =
        smaller (bumped n 1) (range (n+1)) i := by
      ext j
      constructor
      · intro m
        exact mem_filter.mpr ⟨sub m,by
          have v := (mem_filter.mp m).2
          simpa [twice,(mem_range.mp (sub m)).ne,h.ne] using v⟩
      intro m
      obtain ⟨a,b⟩ := mem_filter.mp m
      exact mem_filter.mpr ⟨range_mono (Nat.le_succ _) a,by
        simpa [twice,(mem_range.mp a).ne,h.ne] using b⟩
    rw [twice_prefix sub,e]
    simpa [twice,h.ne] using bump_dom n 1 i (mem_range.mpr h)
  have le := mass_mono (w:=twice n) (fun j _ => twice_non _ _) sub
  rw [first_total] at le
  rw [h] at le
  rw [h,twice_top]
  linarith

theorem prime_blind (n : ℕ) (lo : 2 ≤ n) :
    ∃ w : ℕ → ℝ, integerWeights w ∧ mass w (range (n+2)) = (2:ℝ)^(n+2)+1 ∧
      apart w (range (n+2)) 1 ∧ dominates w (range (n+2)) 1 ∧
      primeView (spectrum edge (range (n+2))) = primeView (spectrum w (range (n+2))) := by
  rcases same_as_one n lo with h|h
  · refine ⟨_,bump_int (n+1) 2,?_,bump_sep _ _,bump_dom _ _,h⟩
    rw [bump_total];norm_num;ring
  exact ⟨_,twice_int n,twice_sum n,twice_sep n,twice_dom n,h⟩

#print axioms prime_blind
end BinarySlices
