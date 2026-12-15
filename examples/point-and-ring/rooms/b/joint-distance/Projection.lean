import Packet

/-! A projection along vectors invisible to the turn has a quadratic
cost at the chosen rival relative to radius 2. -/
noncomputable section
namespace RingLab.Joint
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem project {b q u e : E} {β θ : ℝ}
    (decomp : Remote.transverse b q = u + e) (orth : ⟪u,e⟫ = 0)
    (turn : ⟪b,e⟫ = 0) :
    let old := θ • (b+β • Remote.transverse b q)
    let newV := θ • (b+β • u)
    ⟪b,newV⟫ = ⟪b,old⟫ ∧ ‖newV‖^2 ≤ ‖old‖^2 ∧
    ⟪q,newV⟫ = ⟪q,old⟫ - θ*β*‖e‖^2 := by
  have h : ⟪q,e⟫ = ‖e‖^2 := by
    have t := congrArg (fun a => ⟪a,e⟫) decomp
    rw [Remote.transverse,inner_sub_left,real_inner_smul_left,turn,
      inner_add_left,orth,real_inner_self_eq_norm_sq] at t
    linarith only [t]
  dsimp only
  rw [decomp,smul_add β u e,←add_assoc b (β • u),smul_add θ (b+β • u)]
  have n : ⟪θ • (b+β • u),θ • β • e⟫ = 0 := by
    rw [real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
      inner_add_left,real_inner_smul_left,orth,turn]
    ring
  refine ⟨?_,?_,?_⟩
  · rw [inner_add_right,real_inner_smul_right b (β • e),
        real_inner_smul_right b e,turn]
    ring
  · rw [norm_add_sq_real,n]
    linarith only [sq_nonneg ‖θ • β • e‖]
  · rw [inner_add_right,real_inner_smul_right q (β • e),
        real_inner_smul_right q e,h]
    ring

#print axioms project
end RingLab.Joint
