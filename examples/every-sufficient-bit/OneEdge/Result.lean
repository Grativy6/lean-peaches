import OneEdge.Domination
import OneEdge.Closed
import OneEdge.Induced

/-! The one-edge family for Written on the Wall II, 392f. -/
namespace OneEdge
open SimpleGraph Finset Kind Spacer
variable {r : ℕ}

noncomputable def rhs {α : Type} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] : ℝ :=
  G.matchingNumber + (G.induce (↑(B G) : Set α)).matchingNumber + (X G).card

def leaves {α : Type} [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  (univ.filter fun v => G.degree v = 1).card

theorem leaves_open (r : ℕ) : leaves (graph r false) = 1 := by
  have he : (univ.filter fun v => (graph r false).degree v = 1) = {z z3} := by
    ext v
    simp [leaf]
  rw [leaves, he, card_singleton]

theorem rhs_closed (hr : 1 ≤ r) : rhs (graph r true) = ((10*(3*r+1)+2 : ℕ) : ℝ) := by
  rw [rhs, whole, inside hr, closedXCount hr, ← (show ((3 : ℕ) : ℝ) = 3 by simp),
    ← Nat.cast_add, ← Nat.cast_add]
  congr 1
  omega

theorem rhs_open (hr : 1 ≤ r) : rhs (graph r false) = ((5*(3*r+1)+6 : ℕ) : ℝ) := by
  rw [rhs, whole, inside hr, openXCount, ← (show ((3 : ℕ) : ℝ) = 3 by simp),
    ← Nat.cast_add, ← Nat.cast_add]

/-- The same named subset is optimal for both graphs. All three optimization
values, the two neighbourhood counts, and the single-edge relation are explicit. -/
structure Pair (r : ℕ) : Prop where
  size : Fintype.card (V r) = 10*(3*r+1)+3
  edge : (graph r true).Adj (z z3) (c (last r) S)
  deletion : graph r false = (graph r true).deleteEdges {s(z z3, c (last r) S)}
  conn : ∀ on, (graph r on).Connected
  maximum : ∀ on, (graph r on).maxDegree = 3
  minimum : ∀ on, (graph r on).minDegree = if on then 2 else 1
  oneLeaf : ∀ v, (graph r false).degree v = 1 ↔ v = z z3
  dominates : ∀ on, (graph r on).IsKDominating 2 (chosen r)
  optimum : ∀ on, (graph r on).kDominationNumber 2 = (chosen r).card
  count : (chosen r).card = 5*(3*r+1)+r+2
  matching : ∀ on, (graph r on).matchingNumber = ((5*(3*r+1)+1 : ℕ) : ℝ)
  induced : ∀ on, ((graph r on).induce (↑(B (graph r on)) : Set (V r))).matchingNumber = 3
  xClosed : (X (graph r true)).card = 5*(3*r+1)-2
  xOpen : X (graph r false) = {z z1, z z3}
  before : rhs (graph r true) = ((10*(3*r+1)+2 : ℕ) : ℝ)
  after : rhs (graph r false) = ((5*(3*r+1)+6 : ℕ) : ℝ)
  holds : ((graph r true).kDominationNumber 2 : ℝ) ≤ rhs (graph r true)
  drop : rhs (graph r true) - rhs (graph r false) = ((5*(3*r+1)-4 : ℕ) : ℝ)

theorem switch (hr : 1 ≤ r) : Pair r where
  size := order r
  edge := link r
  deletion := cut r
  conn := connected r
  maximum := max_deg r
  minimum := min_deg r
  oneLeaf := leaf
  dominates := achieves r
  optimum := fun on => (exactGamma r on).trans (chosenSize r).symm
  count := chosenSize r
  matching := whole r
  induced := inside hr
  xClosed := closedXCount hr
  xOpen := openX r
  before := rhs_closed hr
  after := rhs_open hr
  holds := by rw [rhs_closed hr, exactGamma, Nat.cast_le]; omega
  drop := by
    rw [sub_eq_iff_eq_add, rhs_closed hr, rhs_open hr, ← Nat.cast_add]
    congr 1
    omega

/-- Every positive integer occurs as the exact shortfall after one deletion.
The starting graph satisfies the inequality by Pair.holds. -/
theorem everyGap (d : ℕ) (hd : 0 < d) :
    Pair (d+4) ∧ Fintype.card (V (d+4)) = 30*d+133 ∧
    ((graph (d+4) false).kDominationNumber 2 : ℝ) = rhs (graph (d+4) false) + d ∧
    rhs (graph (d+4) false) < ((graph (d+4) false).kDominationNumber 2 : ℝ) := by
  have hr : 1 ≤ d+4 := by omega
  have eq : ((graph (d+4) false).kDominationNumber 2 : ℝ) = rhs (graph (d+4) false) + d := by
    rw [exactGamma, rhs_open hr, ← Nat.cast_add]
    congr 1
    omega
  refine ⟨switch hr, by rw [order]; omega, eq, ?_⟩
  rw [eq]
  exact lt_add_of_pos_right _ (Nat.cast_pos.mpr hd)

/-- No real-valued additive correction determined by leaf count and maximum
degree suffices, even on connected graphs with just one leaf and maximum degree three. -/
theorem noRepair (f : ℕ → ℕ → ℝ) :
    ∃ r : ℕ, Pair r ∧ 2 < Fintype.card (V r) ∧ leaves (graph r false) = 1 ∧
    rhs (graph r false) + f (leaves (graph r false)) (graph r false).maxDegree <
      ((graph r false).kDominationNumber 2 : ℝ) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (f 1 3)
  obtain ⟨p, sz, eq, _⟩ := everyGap (k+1) (by omega)
  refine ⟨_, p, by omega, leaves_open _, ?_⟩
  rw [leaves_open, max_deg, eq]
  exact add_lt_add_right (hk.trans (Nat.cast_lt.mpr (by omega))) _

end OneEdge
