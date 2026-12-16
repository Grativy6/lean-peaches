import QuarterPrice

/-! Four visits (m = 4) permit a shortest list containing two
non-landmarks. This is the first integer scale below the size hypothesis. -/
namespace Mixed
open ExactCut Seven MissingReply

def unusual : List ℕ := [1,4,4,4,6,8,9,11,13,13,13,16]

def bit (i : Model) (b x : ℕ) : Bool :=
  let u := left 4 i
  let v := right 4 i
  decide (x ≤ 17 ∧ x ≠ u ∧ x ≠ v ∧ (indexOf u v x < b ∨ b+5 ≤ indexOf u v x))

theorem bit_correct (i : Model) (b x : ℕ) :
    answer (atCut 4 i b 5) x = bit i b x := by
  apply Bool.eq_iff_iff.mpr
  simp only [answer,bit,decide_eq_true_eq,read (by decide : 2 ≤ 4),visible]

theorem small_matrix : ∀ i j : Model, i ≠ j → ∀ s t : Fin 12,
    3 ≤ (unusual.filter fun x => bit i s x != bit j t x).length := by
  decide +kernel

theorem too_small :
    solves 4 5 unusual 0 1 ∧ unusual.length = 12 ∧ ¬built 4 3 unusual := by
  refine ⟨?_,rfl,?_⟩
  · apply distance_iff.mpr
    intro i j r t hr ht ne
    obtain ⟨s,hs,rfl⟩ := (lists (by decide) i r).mp hr
    obtain ⟨u,hu,rfl⟩ := (lists (by decide) j t).mp ht
    rw [actual]
    simp only [show (4:ℕ)+1 = 5 by rfl,bit_correct]
    exact small_matrix i j ne ⟨s,by omega⟩ ⟨u,by omega⟩
  intro yes
  have h := (fit (by decide : 3 ≤ 4) yes).atEnds
  exact (by decide : ¬3 ≤ unusual.count 1 + unusual.count 16) h
end Mixed
