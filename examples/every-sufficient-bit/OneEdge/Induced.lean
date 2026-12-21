import OneEdge.Neighborhood
import OneEdge.Matching

/-! Three covering vertices and three disjoint edges in the actual induced graph. -/
namespace OneEdge
open SimpleGraph Finset Kind Spacer
variable {r : ℕ}

def cover (r : ℕ) (on : Bool) : Finset (V r) :=
  {z z2, c 0 S, c (far r on) S}

theorem hits (hr : 1 ≤ r) (on : Bool) (u v : V r) (hu : u ∈ B (graph r on))
    (hv : v ∈ B (graph r on)) (e : (graph r on).Adj u v) :
    u ∈ cover r on ∨ v ∈ cover r on := by
  rw [memB hr] at hu hv
  rw [adj] at e
  rcases u with (_|_|_) | ⟨i,k⟩
  all_goals try cases k
  all_goals simp [inB] at hu
  all_goals try simp [cover, c, z, hu]
  all_goals cases on <;> simp [nbr] at e
  all_goals rcases e with rfl | rfl | rfl
  all_goals simp_all [inB, c, z, far]

def uEnd (r : ℕ) (on : Bool) : Spacer → V r
  | z1 => z z2
  | z2 => c 0 S
  | z3 => c (far r on) S

def vEnd (r : ℕ) (on : Bool) : Spacer → V r
  | z1 => z z1
  | z2 => c 0 h
  | z3 => c (far r on) h

theorem inside (hr : 1 ≤ r) (on : Bool) :
    ((graph r on).induce (↑(B (graph r on)) : Set (V r))).matchingNumber = 3 := by
  let W : Set (V r) := ↑(B (graph r on))
  let H := (graph r on).induce W
  have hn := far_ne hr on
  have hn' := Ne.symm hn
  apply le_antisymm
  · have bd := coverUpper H Subtype.val Subtype.val_injective (cover r on)
      (fun u v e => hits hr on u.val v.val u.property v.property (induce_adj.mp e))
    simpa [cover, c, z, hn'] using bd
  · have hu (j : Spacer) : uEnd r on j ∈ B (graph r on) := by
      rw [memB hr]
      cases j <;> simp [uEnd, inB, c, z]
    have hv (j : Spacer) : vEnd r on j ∈ B (graph r on) := by
      rw [memB hr]
      cases j <;> simp [vEnd, inB, c, z]
    let U : Spacer → W := fun j => ⟨uEnd r on j, hu j⟩
    let V' : Spacer → W := fun j => ⟨vEnd r on j, hv j⟩
    have injU : Function.Injective U := by
      intro j k hjk
      have e : uEnd r on j = uEnd r on k := congrArg Subtype.val hjk
      cases j <;> cases k <;> simp [uEnd, c, z, hn, hn'] at e ⊢
    have injV : Function.Injective V' := by
      intro j k hjk
      have e : vEnd r on j = vEnd r on k := congrArg Subtype.val hjk
      cases j <;> cases k <;> simp [vEnd, c, z, hn, hn'] at e ⊢
    have sep (j k : Spacer) : U j ≠ V' k := by
      intro hjk
      have e : uEnd r on j = vEnd r on k := congrArg Subtype.val hjk
      cases j <;> cases k <;> simp [uEnd, vEnd, c, z] at e
    have edge (j : Spacer) : H.Adj (U j) (V' j) := by
      change (graph r on).Adj (uEnd r on j) (vEnd r on j)
      cases j <;> simp [adj, uEnd, vEnd, c, z, nbr]
      all_goals split <;> simp
    have sz : Fintype.card Spacer = 3 := by decide
    simpa [sz] using pairLower H U V' injU injV sep edge

end OneEdge
