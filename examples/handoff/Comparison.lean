import PairSums
import PairStretch

/-!
# Two readings of the same theorem

The Porch's universal comparison and the fixed-budget comparison on Dust
have the same middle term, the table of distances between labeled pair sums.
-/

noncomputable section
open Finset HistorySimplex HiddenSimplex
namespace PairComparison

variable {d T : ℕ} {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The two sets of definitions agree by reduction. An arbitrary single
positive layer, even with different balances, tests every report. -/
theorem one_layer_iff_all (p : Mark d → E) (q : Mark d → F)
    (z y : Fin d → ℤ) (hT : 0 < T) :
    (∀ a b : Fin d → ℕ, ∑ i, a i = T → ∑ i, b i = T →
       dist (hidden p z a) (hidden p z b) = dist (hidden q y a) (hidden q y b)) ↔
    (∀ (w : Fin d → ℤ) (a b : Fin d → ℕ), ∑ i, a i = ∑ i, b i →
       dist (hidden p w a) (hidden p w b) = dist (hidden q w a) (hidden q w b)) :=
  (PairStretch.same_metric_iff p q z y hT).trans (PairSums.same_metric_iff p q).symm

/-- Realize any table of vectors as pair sums. Use 2u for plus and -u for minus. -/
noncomputable def sticks (f : Fin d → Space d) (m : Mark d) : Space d :=
  if m.2 then f m.1 + f m.1 else -f m.1

theorem sticks_pair (f : Fin d → Space d) : PairSums.pair (sticks f) = f := by
  funext i
  simp [PairSums.pair, sticks]

private theorem opposite_gap {i k : Fin d} (hne : i ≠ k) :
    dist (-profile i) (profile k) = Real.sqrt 2 := by
  apply (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by norm_num), dist_eq_norm, norm_sub_sq_real]
  simp [profile, EuclideanSpace.inner_single_left, EuclideanSpace.single_apply, hne]
  norm_num

/-- If even one unordered entry is absent from a regular table, the others
alone cannot force its value for general Euclidean lifts. Fix i and j and
replace the j-th basis vector by the negative of the i-th one. -/
theorem missing_entry (i j : Fin d) (hne : i ≠ j) :
    ∃ p q : Mark d → Space d,
      EqualGaps (PairSums.pair p) (Real.sqrt 2) ∧
      (∀ k l, ¬ (k = i ∧ l = j) → ¬ (k = j ∧ l = i) →
        dist (PairSums.pair p k) (PairSums.pair p l) =
          dist (PairSums.pair q k) (PairSums.pair q l)) ∧
      dist (PairSums.pair q i) (PairSums.pair q j) = 2 ∧
      dist (PairSums.pair p i) (PairSums.pair p j) ≠
        dist (PairSums.pair q i) (PairSums.pair q j) := by
  let f := fun k => if k = j then -profile i else profile k
  refine ⟨sticks (@profile d), sticks f, ?_⟩
  rw [sticks_pair, sticks_pair]
  have gap : dist (f i) (f j) = 2 := by
    simp only [f, if_neg hne, if_true, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ]
    rw [norm_smul]
    norm_num [profile]
  refine ⟨profile_gaps d, ?_, gap, ?_⟩
  · intro k l hkl hlk
    by_cases e : k = l
    · subst k
      simp
    rw [profile_gaps d k l e]
    by_cases u : k = j
    · subst k
      have s : i ≠ l := fun h => hlk ⟨rfl,h.symm⟩
      simpa only [f, if_true, if_neg (Ne.symm e)] using (opposite_gap s).symm
    by_cases v : l = j
    · subst l
      have s : i ≠ k := fun h => hkl ⟨h.symm,rfl⟩
      rw [dist_comm (f k)]
      simpa only [f, if_true, if_neg u] using (opposite_gap s).symm
    simpa only [f, if_neg u, if_neg v] using (profile_gaps d k l e).symm
  · rw [profile_gaps d i j hne, gap]
    intro h
    have hh := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    rw [h] at hh
    norm_num at hh

end PairComparison
