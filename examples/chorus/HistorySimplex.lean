-- Local Lean 4.37.0-rc1 port of the supplied 4.19 source. See MAP.md.
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# One receipt, many histories

A finite family of alternatives shares one public report. Each alternative
has a response profile for possible future queries. Suppose the Euclidean
distance between any two different profiles is the same positive number.

How many alternatives can we keep using b bits of private state and a
decoder into n real Euclidean dimensions, preserving all distances exactly?

The capacity is min (2^b) (n+1). The last section specializes the result
to one dissenter and a query asking which single Yes would lift the hold.

Lean 4.19.0, Mathlib v4.19.0. The bit budget counts variable state only.
The common decoder and any authentication mechanism are outside that budget.
-/

noncomputable section
open Finset Module
open scoped RealInnerProductSpace

namespace HistorySimplex

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def EqualGaps {H E : Type*} [MetricSpace E] (p : H → E) (r : ℝ) : Prop :=
  ∀ i j, i ≠ j → dist (p i) (p j) = r

section Geometry

variable {H E : Type*} [Fintype H] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {p : H → E} {r : ℝ}

/-- All positive equal-gap configurations are affinely independent.
For a putative affine dependence w, sum weighted squared distances to p j.
Expansion makes the sum independent of j. Equal gaps make it -w j * r². -/
theorem independent (hr : 0 < r) (hp : EqualGaps p r) :
    AffineIndependent ℝ p := by
  classical
  rw [affineIndependent_iff_of_fintype]
  intro w hw hvec
  have hv : ∑ i, w i • p i = 0 := by
    rw [← univ.sum_smul_vsub_const_eq_weightedVSub w p (0 : E) hw] at hvec
    simpa using hvec
  have common (j : H) : -(w j * r ^ 2) = ∑ i, w i * ‖p i‖ ^ 2 := by
    have hinner : ∑ i, w i * ⟪p i, p j⟫ = 0 := by
      simpa only [sum_inner, real_inner_smul_left, inner_zero_left] using
        congrArg (fun x : E => ⟪x, p j⟫) hv
    calc
      -(w j * r ^ 2) =
          ∑ i, (w i * r ^ 2 - if i = j then w i * r ^ 2 else 0) := by
            rw [sum_sub_distrib, Fintype.sum_ite_eq', ← sum_mul, hw, zero_mul, zero_sub]
      _ = ∑ i, w i * dist (p i) (p j) ^ 2 := by
            refine sum_congr rfl fun i _ => ?_
            by_cases h : i = j
            · subst i; simp
            · rw [hp i j h, ite_eq_right h, sub_zero]
      _ = ∑ i, (w i * ‖p i‖ ^ 2 - 2 * (w i * ⟪p i, p j⟫) +
          w i * ‖p j‖ ^ 2) := by
            refine sum_congr rfl fun i _ => ?_
            rw [dist_eq_norm, norm_sub_sq_real]
            ring
      _ = _ := by
            rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hinner,
              ← sum_mul, hw, mul_zero, zero_mul, sub_zero, add_zero]
  intro j
  have hconst (i : H) : w i = w j :=
    mul_right_cancel₀ (pow_ne_zero 2 hr.ne') (neg_inj.mp ((common i).trans (common j).symm))
  have hn : Fintype.card H ≠ 0 := Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨j⟩)
  have h : (Fintype.card H : ℝ) * w j = 0 := by
    simpa only [hconst, sum_const, card_univ, nsmul_eq_mul] using hw
  exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hn)

theorem dimension_bound {n : ℕ} {f : H → Space n} (hr : 0 < r) (hf : EqualGaps f r) :
    Fintype.card H ≤ n + 1 := by
  apply (independent hr hf).card_le_finrank_succ.trans
  apply Nat.add_le_add_right
  simpa only [finrank_euclideanSpace_fin] using
    (vectorSpan ℝ (Set.range f)).finrank_le

/-- In the one-dissenter example, coordinate j is one exactly when
a Yes from chair j alone would lift the hold in history i. -/
def profile {m : ℕ} (i : Fin m) : Space m := EuclideanSpace.single i 1

theorem profile_answer {m : ℕ} (i j : Fin m) :
    profile i j = if j = i then 1 else 0 :=
  by
    by_cases h : j = i
    · subst j; simp [profile]
    · simp [profile, h]

theorem profile_gaps (m : ℕ) : EqualGaps (@profile m) (Real.sqrt 2) := by
  intro i j hij
  apply (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by norm_num), dist_eq_norm, norm_sub_sq_real]
  simp [profile, EuclideanSpace.inner_single_left, hij]
  norm_num

/-- Translate the n+1 unit vectors by the first. Their difference space
has dimension n. Orthonormal coordinates preserve all the distances. -/
theorem full_simplex (n : ℕ) (hr : 0 < r) :
    ∃ p : Fin (n+1) → Space n, EqualGaps p r := by
  let u := @profile (n+1)
  let V := vectorSpan ℝ (Set.range u)
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos_of_pos (by norm_num)
  have hV : finrank ℝ V = n :=
    (independent hs (profile_gaps (n+1))).finrank_vectorSpan (Fintype.card_fin _)
  let q : Fin (n+1) → V := fun i =>
    ⟨u i - u 0, vsub_mem_vectorSpan ℝ (Set.mem_range_self i) (Set.mem_range_self 0)⟩
  let T := ((stdOrthonormalBasis ℝ V).reindex (finCongr hV)).repr
  refine ⟨fun i => (r / Real.sqrt 2) • T (q i), ?_⟩
  intro i j hij
  have hq : dist (q i) (q j) = Real.sqrt 2 := by
    change dist (u i - u 0) (u j - u 0) = _
    rw [dist_sub_right]
    exact profile_gaps _ i j hij
  rw [dist_smul₀, T.isometry.dist_eq, hq, Real.norm_eq_abs, abs_of_pos (div_pos hr hs),
      div_mul_cancel₀ _ hs.ne']

theorem fits_iff (n : ℕ) (hr : 0 < r) :
    (∃ f : H → Space n, EqualGaps f r) ↔ Fintype.card H ≤ n + 1 := by
  constructor
  · rintro ⟨f, hf⟩
    exact dimension_bound hr hf
  · intro h
    obtain ⟨p, hp⟩ := full_simplex n hr
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card H ≤ Fintype.card (Fin (n + 1)) by simpa using h)
    exact ⟨fun i => p (e i), fun i j hij => hp _ _ (e.injective.ne hij)⟩

end Geometry

section Handoff
variable {H E : Type*} [Fintype H] [MetricSpace E] {p : H → E} {r : ℝ}

/-- Every history shares the same public value. Only the private b-bit symbol
can vary. Decode the symbol to a point, then recover the entire response
profile from the point. No constraint is imposed on unused symbols. -/
def Handoff (p : H → E) (b n : ℕ) : Prop :=
  ∃ (write : H → Fin (2^b)) (draw : Fin (2^b) → Space n) (read : Space n → E),
    (∀ i, read (draw (write i)) = p i) ∧
    ∀ i j, dist (draw (write i)) (draw (write j)) = dist (p i) (p j)

omit [Fintype H] in
theorem gaps_injective (hr : 0 < r) (hp : EqualGaps p r) : Function.Injective p := by
  intro i j h
  by_contra hij
  have hd := hp i j hij
  rw [h, dist_self] at hd
  exact hr.ne hd

/-- Sharp joint capacity. The common distance may be any positive real.
The profile space can be any metric space with the indicated equal gaps. -/
theorem handoff_iff [Nonempty E] (hr : 0 < r) (hp : EqualGaps p r) (b n : ℕ) :
    Handoff p b n ↔ Fintype.card H ≤ min (2^b) (n+1) := by
  classical
  constructor
  · rintro ⟨write, draw, read, hread, hdist⟩
    have hwrite : Function.Injective write := by
      intro i j h
      apply gaps_injective hr hp
      rw [← hread i, ← hread j, h]
    apply le_min
    · simpa using Fintype.card_le_of_injective write hwrite
    · exact dimension_bound (f := fun i => draw (write i)) hr fun i j hij =>
        (hdist i j).trans (hp i j hij)
  · intro h
    obtain ⟨hb, hn⟩ := le_min_iff.mp h
    obtain ⟨f, hf⟩ := (fits_iff (H := H) n hr).mpr hn
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card H ≤ Fintype.card (Fin (2^b)) by simpa using hb)
    obtain ⟨a⟩ := ‹Nonempty E›
    let draw := Function.extend e f (fun _ => (0 : Space n))
    let read := Function.extend f p (fun _ => a)
    have he (i : H) : draw (e i) = f i := e.injective.extend_apply _ _ i
    refine ⟨e, draw, read, ?_, ?_⟩
    · intro i
      rw [he]
      exact (gaps_injective hr hf).extend_apply _ _ i
    · intro i j
      rw [he, he]
      by_cases hij : i = j
      · subst i; simp
      · exact (hf i j hij).trans (hp i j hij).symm

end Handoff

section Consent

/-- k agreed initially unless k was the sole dissenter i.
Exactly one selected chair j sets its own response to Yes. -/
def clears {m : ℕ} (i j : Fin m) : Prop := ∀ k : Fin m, k ≠ i ∨ k = j

theorem initially_held {m : ℕ} (i : Fin m) : ¬ (∀ k : Fin m, k ≠ i) :=
  fun h => h i rfl

theorem clears_iff {m : ℕ} (i j : Fin m) : clears i j ↔ profile i j = 1 := by
  rw [profile_answer]
  by_cases h : j = i
  · subst j
    simp [clears, or_iff_not_imp_left]
  · simp only [ite_eq_right h]
    exact iff_of_false (fun hc => h ((hc i).resolve_left (not_not.mpr rfl)).symm) zero_ne_one

theorem chairs_iff (m b n : ℕ) :
    Handoff (@profile m) b n ↔ m ≤ min (2^b) (n+1) := by
  simpa using handoff_iff (Real.sqrt_pos_of_pos (by norm_num)) (profile_gaps m) b n

/-- A triangle and a tetrahedron fit the same two-bit alphabet. -/
theorem fourth_chair : Handoff (@profile 3) 2 2 ∧
    ¬ Handoff (@profile 4) 2 2 ∧ Handoff (@profile 4) 2 3 := by
  simp only [chairs_iff]
  decide

theorem seventeen : Handoff (@profile 17) 5 16 ∧
    (∀ n, ¬ Handoff (@profile 17) 4 n) ∧
    (∀ b, ¬ Handoff (@profile 17) b 15) := by
  simp only [chairs_iff, le_min_iff]
  norm_num

end Consent
end HistorySimplex

#print axioms HistorySimplex.independent
#print axioms HistorySimplex.fits_iff
#print axioms HistorySimplex.handoff_iff
#print axioms HistorySimplex.clears_iff
#print axioms HistorySimplex.chairs_iff
#print axioms HistorySimplex.fourth_chair
#print axioms HistorySimplex.seventeen
