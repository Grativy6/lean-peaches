import RequiredPair

namespace ExactCut
open Finset Seven BinarySlices.Ticket

theorem one_end {m : ℕ} {q : Finset ℕ} (hm : 3 ≤ m) (ok : separates m (m+1) q)
    (short : q.card ≤ 4) : 1 ∈ q ∨ 4*m ∈ q := by
  by_contra! bad
  have size : 2 ≤ m := by omega
  have lo := quarter hm ok short
  have hi := three_quarters hm ok short
  have avoid (s t u v : ℕ) (hs : s+(m+1) ≤ 4*m) (ht : t+(m+1) ≤ 4*m)
      (bound : ∀ x, ¬(x ∈ atCut m 0 s (m+1) ↔ x ∈ atCut m 2 t (m+1)) →
          x = 1 ∨ x = 4*m ∨ x = u ∨ x = v) :
      ∃ x ∈ q, x = u ∨ x = v := by
    obtain ⟨x,hx,e⟩ := must size ok 0 2 (by decide) s t hs ht bound
    refine ⟨x,hx,?_⟩
    rcases e with rfl|rfl|h
    · exact (bad.1 hx).elim
    · exact (bad.2 hx).elim
    exact h
  have mid : ∃ x ∈ q, x = 0 ∨ x = 2*m ∨ x = 2*m+1 := by
    have bound (x : ℕ) (diff : ¬(x ∈ atCut m 0 0 (m+1) ↔ x ∈ atCut m 2 1 (m+1))) :
        x = 4*m ∨ x = 0 ∨ x = 2*m ∨ x = 2*m+1 := by
      simp only [a size,c size,visible,indexOf] at diff
      split_ifs at diff <;> omega
    obtain ⟨x,hx,e⟩ := must size ok 0 2 (by decide) 0 1 (by omega) (by omega) bound
    exact ⟨x,hx,e.resolve_left (by rintro rfl;exact bad.2 hx)⟩
  have upper : ∃ x ∈ q, x = 2*m+2 ∨ x = 2*m+3 := by
    apply avoid m (m+1) _ _ (by omega) (by omega)
    intro x
    simp only [a size,c size,visible,indexOf]
    split_ifs <;> omega
  have lower : ∃ x ∈ q, x = 2*m-1 ∨ x = 2*m-2 := by
    apply avoid (2*m-1) (2*m-2) _ _ (by omega) (by omega)
    intro x
    simp only [a size,c size,visible,indexOf]
    split_ifs <;> omega
  obtain ⟨x,hx,ix⟩ := mid
  obtain ⟨y,hy,iy⟩ := upper
  obtain ⟨z,hz,iz⟩ := lower
  let t : Finset ℕ := {m,3*m+1,x,y,z}
  have sub : t ⊆ q := by
    intro a ha
    simp only [t,mem_insert,mem_singleton] at ha
    rcases ha with e|e|e|e|e <;> subst a <;> assumption
  have card : t.card = 5 := by
    unfold t
    repeat rw [card_insert_of_notMem (by simp; omega)]
    simp
  exact (by omega : ¬t.card ≤ q.card) (card_le_card sub)
end ExactCut
