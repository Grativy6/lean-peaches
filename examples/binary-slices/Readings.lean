import Frontier
import Grid

/-! Direct union readings and a control on nine cells. -/
namespace SharedSlices.Masks

/-- In order ABC, BC, AC, AB, C, B, A. Triple coverage counts once. -/
noncomputable def unions (m : Masks) : List ℝ :=
  [m.used,
   m.b + m.c + m.overlap, m.a + m.c + m.overlap, m.a + m.b + m.overlap,
   m.c + m.ac + m.bc + m.abc, m.b + m.ab + m.bc + m.abc,
   m.a + m.ab + m.ac + m.abc]

theorem reflected (m : Masks) :
    m.unions = m.levels.map (fun v => m.used - v) := by
  simp [unions,levels,used,overlap]
  repeat' first | apply And.intro | linarith

theorem same_gap (m : Masks) (d : ℝ) : m.unions.Pairwise (apart d) ↔ m.resolves d := by
  rw [reflected,List.pairwise_map]
  have h : (fun u v => apart d (m.used-u) (m.used-v)) = apart d :=
    funext fun u => funext fun v => propext (reflect _ _ _ _)
  rw [h]
  rfl

/-- Both masks below use mass one and have the same three private
pieces. The three shared ninths are placed differently. -/
noncomputable def splitPairs : Masks := ⟨1/9,2/9,3/9,1/9,1/9,1/9,0⟩
noncomputable def sameThree : Masks := ⟨1/9,2/9,3/9,0,0,0,3/9⟩

theorem nine :
    splitPairs.valid (1/3) ∧ sameThree.valid (1/3) ∧
    splitPairs.unions = [1,8/9,7/9,6/9,5/9,4/9,3/9] ∧
    sameThree.unions = [1,8/9,7/9,6/9,6/9,5/9,4/9] := by
  norm_num [splitPairs,sameThree,valid,unions,used,overlap]

theorem fractional :
    SharedSlices.best (5/18) = 1/9 ∧ ¬∃ p, Grid.works p 18 5 2 :=
  ⟨by norm_num [SharedSlices.best], Grid.eighteen.2⟩

#print axioms same_gap
#print axioms nine
#print axioms fractional
end SharedSlices.Masks
