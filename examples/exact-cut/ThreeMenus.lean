import RequiredEnd
import ExactPrice

namespace ExactCut
open Finset Seven BinarySlices.Ticket

theorem full_size {m : ℕ} (hm : 3 ≤ m) {q : Finset ℕ}
    (ok : separates m (m+1) q) : 4 ≤ (q ∩ full m).card := by
  let xs := (q ∩ full m).toList
  have size : 2 ≤ m := by omega
  have good : solves m (m+1) xs 0 0 := by
    apply (MissingReply.target_iff (@truth m (m+1)) label xs 0 0).mpr
    intro r t ne
    change 0 < (xs.filter fun x => truth r x != truth t x).length
    rw [List.length_pos_iff]
    intro bad
    apply ne
    apply restrict ok _ _ _ _ r.property t.property
    intro x hx
    by_contra diff
    have z : truth r x ≠ truth t x := by simpa [truth,answer] using diff
    have h : x ∈ xs.filter (fun y => truth r y != truth t y) :=
      List.mem_filter.mpr ⟨by simpa [xs] using hx,bne_iff_ne.mpr z⟩
    simp [bad] at h
  have four := (minimum size (show m ≤ m+1 by omega) (by omega) 0 0).2
    (show xs.length ∈ {n | ∃ ys : List ℕ, ys.length = n ∧ solves m (m+1) ys 0 0}
      from ⟨xs,rfl,good⟩)
  simpa [xs,MissingReply.gap] using four

theorem with_first {m : ℕ} (hm : 3 ≤ m) {q : Finset ℕ}
    (ok : separates m (m+1) q) (short : q.card ≤ 4) (first : 1 ∈ q) :
    q = swap m (4*m) ∨ q = swap m (2*m+1) := by
  have low := quarter hm ok short
  have high := three_quarters hm ok short
  have atLeast : 4 ≤ q.card := (full_size hm ok).trans (card_le_card inter_subset_left)
  let v : Finset ℕ := {1,m,3*m+1}
  have sub : v ⊆ q := by
    intro x hx
    simp [v] at hx
    rcases hx with e|e|e <;> subst x <;> assumption
  have count : v.card = 3 := by
    unfold v
    repeat rw [card_insert_of_notMem (by simp; omega)]
    simp
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (q \ v).card by
    rw [card_sdiff_of_subset sub]; omega)
  obtain ⟨mem,miss⟩ := mem_sdiff.mp hx
  have eq := eq_of_subset_of_card_le (insert_subset mem sub)
    (by rw [card_insert_of_notMem miss,count]; exact short)
  have form : q = swap m x := by rw [← eq];ext;simp [v,swap];tauto
  rw [form] at ok
  rcases ((options (by omega) (by omega) (by omega) x).mp ok).2 with e|⟨_,e⟩
  · exact Or.inl (by rw [form,e])
  exact Or.inr (by rw [form,e])

theorem classification {m : ℕ} (hm : 3 ≤ m) (q : Finset ℕ) (short : q.card ≤ 4) :
    separates m (m+1) q ↔ q = swap m (4*m) ∨ q = swap m (2*m+1) ∨ q = {4*m,3*m+1,m,2*m} := by
  have size : 2 ≤ m := by omega
  constructor
  · intro ok
    rcases one_end hm ok short with first|last
    · exact (with_first hm ok short first).imp_right Or.inl
    have inside := eq_of_subset_of_card_le (inter_subset_left (s₁:=q) (s₂:=full m))
      (short.trans (full_size hm ok))
    have le (x : ℕ) (hx : x ∈ q) : x ≤ 4*m+1 :=
      Nat.le_of_lt_succ (mem_range.mp (mem_inter.mp (show x ∈ q ∩ full m by rw [inside];exact hx)).2)
    have rev := reversed size ok le
    have one : 1 ∈ q.image (flipAt m) := mem_image.mpr ⟨4*m,last,by unfold flipAt;omega⟩
    have twice : (q.image (flipAt m)).image (flipAt m) = q := by
      rw [image_image]
      refine Eq.trans ?_ (show q.image id = q from image_id)
      apply image_congr
      intro x hx
      have := le x hx
      simp only [Function.comp_apply,flipAt,id]
      omega
    rcases with_first hm rev (card_image_le.trans short) one with h|h
    · rw [h] at twice
      left
      rw [← twice]
      ext
      simp [swap,flipAt]
      omega
    rw [h] at twice
    right; right
    rw [← twice]
    ext
    simp [swap,flipAt]
    omega
  rintro (rfl|rfl|rfl)
  · exact stable size (by omega)
  · exact special size
  exact other size

theorem six (q : Finset ℕ) (short : q.card ≤ 4) :
    separates 16 17 q ↔ q = {1,16,49,64} ∨ q = {1,16,49,33} ∨ q = {64,49,16,32} :=
  classification (m:=16) (by decide) q short
end ExactCut
