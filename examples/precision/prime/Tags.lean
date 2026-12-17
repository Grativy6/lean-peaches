import Delay

/-! Keep the entire exact ramp through N plus any finite diagnostic.
The diagnostic may depend on the unknown prime or on the centering constant. -/
namespace Quiet24
open New Finset Real
noncomputable section
variable {P R : Parameters} {N : ℕ} {S : Finset ℕ}

def past (P : Parameters) (N : ℕ) (R : Parameters) (x : Set.Ioc (0:ℝ) (N:ℝ)) :=
  ramp R P.q₀ x

theorem unchanged (h : Fits P N R) : past P N R = past P N P := by
  funext x
  obtain ⟨x,lo,hi⟩ := x
  change ramp R P.q₀ x = ramp P P.q₀ x
  rw [expansion R lo hi,expansion P lo hi]
  refine sum_congr rfl fun n hn ↦ ?_
  rcases (mem_Icc.mp hn).2.eq_or_lt with rfl|smaller
  · rw [posPart_eq_zero.mpr (sub_nonpos.mpr (one_div_le_one_div_of_le lo hi)),mul_zero,mul_zero]
  · rw [h.2.2 n smaller]

/-- A diagnostic can consume some of the missing bits. The reader sees
all real cutoffs in the prefix and can have arbitrary decoding power. -/
theorem price (P : Parameters)
    (ok : ∀ p ∈ S, N ≤ p ∧ p < P.d ∧ p.Prime ∧ p ≡ 1 [MOD P.q₀])
    {L A : Type} [Fintype L] [Fintype A] (tag : Parameters → L) (save : Parameters → A)
    (read : (Set.Ioc (0:ℝ) (N:ℝ) → ℝ) → L → A → S → ℝ)
    (works : ∀ R, Fits P N R → ∀ i : S,
      read (past P N R) (tag R) (save R) i = lambdaKResidueClass R.d P.q₀ i) :
    2^#S ≤ Fintype.card L * Fintype.card A := by
  rw [← Fintype.card_prod]
  apply lower P ok
  refine ⟨fun R ↦ (tag R,save R),fun z ↦ read (past P N P) z.1 z.2,?_⟩
  intro R h i
  exact (congrArg (fun u ↦ read u (tag R) (save R) i) (unchanged h).symm).trans (works R h i)

theorem no_reader (P : Parameters)
    (ok : ∀ p ∈ S, N ≤ p ∧ p < P.d ∧ p.Prime ∧ p ≡ 1 [MOD P.q₀])
    {L : Type} [Fintype L] (tag : Parameters → L) (small : Fintype.card L < 2^#S) :
    ¬ ∃ read : (Set.Ioc (0:ℝ) (N:ℝ) → ℝ) → L → S → ℝ,
      ∀ R, Fits P N R → ∀ i : S,
        read (past P N R) (tag R) i = lambdaKResidueClass R.d P.q₀ i := by
  rintro ⟨read,works⟩
  have h := price P ok tag (fun _ ↦ ()) (fun f t _ ↦ read f t) works
  exact small.not_ge (by simpa using h)

end
end Quiet24
