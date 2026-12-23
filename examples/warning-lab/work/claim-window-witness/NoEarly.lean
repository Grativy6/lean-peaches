import RunnerUp
namespace Window.Witness
open Window.K Window.Warning Window.Block Window.Samples
set_option exponentiation.threshold 1200000

theorem tight_depth (n d : ℕ) (hi : early n) (ne : n≠33) (paid : 2^d ∣ ways n 16) :
    d≤n.log2+18 := by
  by_contra! gt
  exact ne ((top _ hi).mp (dvd_trans (Nat.pow_dvd_pow _ gt) paid))

theorem unique_record (n : ℕ) (hi : early n) :
    n.log2+19 ≤ (ways n 16).trailingZeros ↔ n=33 := by
  have p := true_depth (positive n 16)
  rw [←top n hi]
  constructor
  · exact fun le => dvd_trans (Nat.pow_dvd_pow _ le) p.1
  · intro h
    by_contra! fail
    exact p.2 (dvd_trans (Nat.pow_dvd_pow _ fail) h)

theorem tight_all (n d : ℕ) (hi : early n) (paid : 2^d ∣ ways n 16) :
    d≤n.log2+27 := by
  by_cases e : n=33
  · subst n
    rw [(odd_half 16).1] at paid
    have small := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp paid
    change d≤5+27
    exact small
  · have := tight_depth n d hi e paid
    omega

-- No early row can pay for this whole family of comparisons using
-- just four branch digits and the zeros in the measured legal count.
theorem no_early (n d : ℕ) (hi : early n) (paid : 2^d ∣ ways n 16) :
    ¬ Pass 16 15 n.log2 (4+d) := by
  have lim := tight_all _ _ hi paid
  intro h
  have bad := floor_test h
  change 16*16*(n.log2+3+13)<2*15*(4+d) at bad
  omega

theorem all_parameters (n d v : ℕ) (hi : early n) (paid : 2^d ∣ ways n 16) :
    ¬ Possible 16 15 n.log2 (4+d) v :=
  fun h => no_early n d hi paid (necessary (by decide) (by decide) h)

theorem best_constant (b : ℕ) :
    (∀ n d, early n → 2^d ∣ ways n 16 → d≤n.log2+b) ↔ 27≤b := by
  constructor
  · intro h
    have p := h 33 32 (by unfold early;decide +kernel)
      (by rw [(odd_half 16).1])
    change 32≤5+b at p
    omega
  · intro hi n d e t
    exact (tight_all n d e t).trans (by omega)

theorem second_constant (b : ℕ) :
    (∀ n d, early n → n≠33 → 2^d ∣ ways n 16 → d≤n.log2+b) ↔ 18≤b := by
  constructor
  · intro h
    let x := prefixAt 9 179515
    have secondX : second x := Or.inr (Or.inr rfl)
    have hx := (three_lengths x secondX).1
    have ne := mt (million_bits x hx).mpr (three_depths x secondX).2
    have cost := h x (x.log2+18) hx ne ((winners _ hx).mpr (.inr secondX))
    omega
  · intro hi n d e ne t
    exact (tight_depth n d e ne t).trans (by omega)

end Window.Witness
