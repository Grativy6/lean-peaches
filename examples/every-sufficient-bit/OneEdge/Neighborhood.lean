import OneEdge.Counts
import OneEdge.Geometry

/-! The union of open neighbourhoods, with the exact filters used in 392f. -/
namespace OneEdge
open SimpleGraph Finset Kind Spacer
variable {r : ℕ}

section Filter
variable {α : Type} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]

def N (D : Finset α) := univ.filter fun v => ∃ u ∈ D, G.Adj u v

def B := N G (univ.filter fun v => G.degree v = 2)

def X := univ.filter fun v => (G.neighborFinset v ∩
    N G (univ.filter fun w => G.degree w = G.minDegree)).card = 1

end Filter

def far (r : ℕ) (on : Bool) : I r := if on then last r else down (last r)

theorem far_ne (hr : 1 ≤ r) (on : Bool) : far r on ≠ 0 := by
  cases on <;> simp [far, down, last, Fin.ext_iff, -Fin.val_eq_zero_iff] <;> omega

def inB (on : Bool) : V r → Prop
  | .inl _ => True
  | .inr (i,S) => i = 0 ∨ i = far r on
  | .inr (_,a) | .inr (_,b) | .inr (_,h) => True
  | .inr _ => False

theorem viaNbr (on : Bool) (v : V r) :
    v ∈ B (graph r on) ↔ ∃ w ∈ nbr on v, (nbr on w).length = 2 := by
  simp only [B, N, mem_filter, mem_univ, true_and, deg, adj]
  exact ⟨fun ⟨w,h1,h2⟩ => ⟨w,reverse on w v h2,h1⟩,
    fun ⟨w,h1,h2⟩ => ⟨w,h2,reverse on v w h1⟩⟩

/-- Both graphs have all three spacers, three vertices per block,
and two sites in B. The second site moves by one step. -/
theorem memB (hr : 1 ≤ r) (on : Bool) (v : V r) :
    v ∈ B (graph r on) ↔ inB on v := by
  rw [viaNbr]
  rcases v with (_|_|_) | ⟨i,k⟩
  all_goals try cases k
  all_goals simp only [nbr, inB]
  all_goals try split_ifs
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, or_and_right,
    exists_or, exists_eq_left]
  all_goals simp [c, z, left, right, -Fin.val_eq_zero_iff]
  all_goals cases on <;> simp [far, last, down, up, Fin.ext_iff, -Fin.val_eq_zero_iff] at *
  all_goals split_ifs <;> simp_all [apply_ite List.length, -Fin.val_eq_zero_iff] <;> omega

theorem openX (r : ℕ) : X (graph r false) = {z z1, z z3} := by
  have ha : N (graph r false)
      (univ.filter fun v => (graph r false).degree v = (graph r false).minDegree) =
      {z z2} := by
    ext v
    simp [N, min_deg, leaf, adj, nbr, z]
  ext v
  have eq : (graph r false).Adj v (z z2) ↔ (graph r false).Adj (z z2) v :=
    ⟨fun e => e.symm, fun e => e.symm⟩
  simp only [X, ha, mem_filter, mem_univ, true_and, inter_comm _ {z z2}]
  have he : z z2 ∈ (graph r false).neighborFinset v ↔ v ∈ ({z z1, z z3} : Finset (V r)) := by
    rw [mem_neighborFinset, eq, adj]
    simp [nbr,z]
  rw [← he]
  by_cases hv : z z2 ∈ (graph r false).neighborFinset v
  · rw [inter_eq_left.mpr (singleton_subset_iff.mpr hv)]
    simp [hv]
  · have hn : {z z2} ∩ (graph r false).neighborFinset v = ∅ := by
      ext w
      simp [hv]
    simp [hn,hv]

theorem openXCount (r : ℕ) : (X (graph r false)).card = 2 := by
  simp [openX, z]

end OneEdge
