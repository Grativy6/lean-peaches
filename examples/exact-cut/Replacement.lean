import Landmarks

/-! Keep the first three questions and allow the fourth address to be
any natural number. The complement of each menu works by reflection. -/
namespace ExactCut
open Seven Finset BinarySlices.Ticket

theorem early {m d x : ℕ} (hm : 2 ≤ m) (pos : 1 ≤ d) (short : d < m)
    (ok : separates m d (swap m x)) : x = 4*m := by
  have test := missed hm (by omega) ok
  by_cases unit : d = 1
  · have v : ¬(x ∈ atCut m 0 (2*m+1-d) d ↔ x ∈ atCut m 2 1 d) := by
      apply test <;> (first | omega | (simp only [a hm,c hm,visible,indexOf]; split_ifs <;> omega))
    have w : ¬(x ∈ atCut m 0 (2*m-d) d ↔ x ∈ atCut m 2 1 d) := by
      apply test <;> (first | omega | (simp only [a hm,c hm,visible,indexOf]; split_ifs <;> omega))
    simp only [a hm,c hm,visible,indexOf] at v w
    split_ifs at * <;> omega
  have u : ¬(x ∈ atCut m 0 0 d ↔ x ∈ atCut m 2 0 d) := by
    apply test <;> (first | omega | (simp only [a hm,c hm,visible,indexOf]; split_ifs <;> omega))
  have v : ¬(x ∈ atCut m 0 (2*m+1-d) d ↔ x ∈ atCut m 2 0 d) := by
    apply test <;> (first | omega | (simp only [a hm,c hm,visible,indexOf]; split_ifs <;> omega))
  have w : ¬(x ∈ atCut m 0 (2*m-d) d ↔ x ∈ atCut m 2 0 d) := by
    apply test <;> (first | omega | (simp only [a hm,c hm,visible,indexOf]; split_ifs <;> omega))
  simp only [a hm,c hm,visible,indexOf] at u v w
  split_ifs at * <;> omega

theorem boundary {m x : ℕ} (hm : 2 ≤ m)
    (ok : separates m m (swap m x)) : x = 4*m := by
  have test := missed hm (by omega) ok
  have u : ¬(x ∈ atCut m 0 0 m ↔ x ∈ atCut m 2 1 m) := by
    apply test <;> (first | omega | (simp only [a hm,c hm,visible,indexOf]; split_ifs <;> omega))
  have v : ¬(x ∈ atCut m 0 (m+1) m ↔ x ∈ atCut m 2 0 m) := by
    apply test <;> (first | omega | (simp only [a hm,c hm,visible,indexOf]; split_ifs <;> omega))
  have w : ¬(x ∈ atCut m 0 1 m ↔ x ∈ atCut m 2 1 m) := by
    apply test <;> (first | omega | (simp only [a hm,c hm,visible,indexOf]; split_ifs <;> omega))
  simp only [a hm,c hm,visible,indexOf] at u v w
  split_ifs at * <;> omega

theorem late {m d x : ℕ} (hm : 2 ≤ m) (long : m < d) (small : d < 2*m)
    (ok : separates m d (swap m x)) : x = 4*m ∨ (d = m+1 ∧ x = 2*m+1) := by
  have test := missed hm small ok
  have u : ¬(x ∈ atCut m 0 0 d ↔ x ∈ atCut m 2 1 d) := by
    apply test <;> (first | omega | (simp only [a hm,c hm,visible,indexOf]; split_ifs <;> omega))
  have v : ¬(x ∈ atCut m 0 (m-1) d ↔ x ∈ atCut m 2 1 d) := by
    apply test <;> (first | omega | (simp only [a hm,c hm,visible,indexOf]; split_ifs <;> omega))
  simp only [a hm,c hm,visible,indexOf] at u v
  split_ifs at * <;> omega

theorem options {m d : ℕ} (hm : 2 ≤ m) (pos : 1 ≤ d) (fits : d ≤ 4*m) (x : ℕ) :
    separates m d (swap m x) ↔
      d < 2*m ∧ (x = 4*m ∨ (d = m+1 ∧ x = 2*m+1)) := by
  constructor
  · intro ok
    have small : d < 2*m := by
      by_contra! big
      obtain ⟨r,u,v⟩ := collapse hm big fits
      exact (by decide : (1:Model) ≠ 2) (ok _ _ _ _ u v (fun _ _ => Iff.rfl))
    refine ⟨small,?_⟩
    rcases lt_trichotomy d m with lt|eq|gt
    · exact Or.inl (early hm pos lt ok)
    · subst d
      exact Or.inl (boundary hm ok)
    exact late hm gt small ok
  rintro ⟨small,rfl|⟨rfl,rfl⟩⟩
  · exact stable hm small
  exact special hm

theorem sixteen {d : ℕ} (pos : 1 ≤ d) (fits : d ≤ 64) (x : ℕ) :
    separates 16 d {1,16,49,x} ↔ d < 32 ∧ (x = 64 ∨ (d = 17 ∧ x = 33)) :=
  options (m:=16) (by decide) pos fits x
end ExactCut
