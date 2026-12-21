import OneEdge.Neighborhood

/-! Exactly two cells lose one contribution to the closed-graph count. -/
namespace OneEdge
open SimpleGraph Finset Kind Spacer
variable {r : ℕ}

theorem closedX (v : V r) : v ∈ X (graph r true) ↔
    ((nbr true v).map (bit (B (graph r true)))).sum = 1 := by
  have ha : N (graph r true)
      (univ.filter fun w => (graph r true).degree w = (graph r true).minDegree) =
      B (graph r true) := by simp [B, min_deg]
  have he : (graph r true).neighborFinset v ∩ B (graph r true) =
      (B (graph r true)).filter ((graph r true).Adj v) := by
    ext w
    simp [and_comm]
  simp only [X, mem_filter, mem_univ, true_and, ha, he, neighbor_count]

theorem spacer_zero (hr : 1 ≤ r) (j : Spacer) : bit (X (graph r true)) (z j) = 0 := by
  cases j <;> simp [bit, closedX, nbr, z, c, memB hr, inB, far]

def firstIn (r : ℕ) (hr : 1 ≤ r) : I r := ⟨1, by omega⟩

theorem blockCount (hr : 1 ≤ r) (i : I r) :
    mass (bit (X (graph r true))) i =
    4 + if i = 0 ∨ i = last r then 1 else 0 := by
  by_cases hi : i = 0 ∨ i = last r <;>
    simp [mass, bit, closedX, c, nbr, memB hr, inB, far, hi]

theorem cell (hr : 1 ≤ r) (i : I r) :
    bit (X (graph r true)) (c i S) + mass (bit (X (graph r true))) i +
    (if i = firstIn r hr then 1 else 0) + (if i = down (last r) then 1 else 0) = 5 := by
  rw [blockCount hr]
  by_cases hl : i.val = 0 <;> by_cases hu : i.val = 3*r
  all_goals simp [bit, closedX, c, nbr, left, right, hl, hu, memB hr, inB, far,
    down, up, last, firstIn, z, Fin.ext_iff, -Fin.val_eq_zero_iff]
  all_goals try split_ifs
  all_goals omega

theorem closedXCount (hr : 1 ≤ r) : (X (graph r true)).card = 5*(3*r+1)-2 := by
  have ht : (∑ i : I r, (bit (X (graph r true)) (c i S) + mass (bit (X (graph r true))) i +
      (if i = firstIn r hr then 1 else 0) + (if i = down (last r) then 1 else 0))) =
      ∑ _ : I r, (5 : ℕ) := sum_congr rfl fun i _ => cell hr i
  have hc : Fintype.card (I r) = 3*r+1 := Fintype.card_fin _
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_const,
    smul_eq_mul, card_univ, hc] at ht
  rw [split_card, spacer_zero hr, spacer_zero hr, spacer_zero hr]
  omega

end OneEdge
