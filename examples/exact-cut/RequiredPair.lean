import Mirror

/-! In the exceptional window a short menu must include the two
quarter gaps. Each has five independent alternatives to exclude. -/
namespace ExactCut
open Finset Seven BinarySlices.Ticket

theorem restrict {m d : ℕ} {q : Finset ℕ} (ok : separates m d q) :
    separates m d (q ∩ full m) := by
  intro i j r t hr ht same
  apply ok i j r t hr ht
  intro x hx
  by_cases h : x ∈ full m
  · exact same x (mem_inter.mpr ⟨hx,h⟩)
  exact iff_of_false (fun a => h (mem_sdiff.mp (hr.1.1.1 a)).1)
    (fun a => h (mem_sdiff.mp (ht.1.1.1 a)).1)

theorem must {m d : ℕ} {q : Finset ℕ} (hm : 2 ≤ m) (ok : separates m d q)
    (i j : Model) (ne : i ≠ j) (u v : ℕ) (p : u+d ≤ 4*m) (r : v+d ≤ 4*m)
    {zone : ℕ → Prop} (bound : ∀ x, ¬(x ∈ atCut m i u d ↔ x ∈ atCut m j v d) → zone x) :
    ∃ x ∈ q, zone x := by
  by_contra! bad
  apply ne
  apply ok i j _ _ ((lists hm i _).mpr ⟨u,p,rfl⟩) ((lists hm j _).mpr ⟨v,r,rfl⟩)
  exact fun x hx => of_not_not (fun diff => bad x hx (bound x diff))

theorem quarter {m : ℕ} {q : Finset ℕ} (hm : 3 ≤ m) (ok : separates m (m+1) q)
    (short : q.card ≤ 4) : m ∈ q := by
  by_contra miss
  have size : 2 ≤ m := by omega
  have force (i j : Model) (ne : i ≠ j) (u v y : ℕ)
      (p : u+(m+1) ≤ 4*m) (r : v+(m+1) ≤ 4*m)
      (bound : ∀ x, ¬(x ∈ atCut m i u (m+1) ↔ x ∈ atCut m j v (m+1)) → x = m ∨ x = y) :
      y ∈ q := by
    obtain ⟨x,hx,h⟩ := must size ok i j ne u v p r bound
    rcases h with rfl|rfl
    · contradiction
    exact hx
  have h₁ : 1 ∈ q := by
    apply force 0 1 (by decide) (3*m-2) (3*m-2) _ (by omega) (by omega)
    intro x
    simp only [a size,b size,visible,indexOf]
    split_ifs <;> omega
  have h₂ : 2*m ∈ q := by
    apply force 1 2 (by decide) (2*m) (2*m) _ (by omega) (by omega)
    intro x
    simp only [b size,c size,visible,indexOf]
    split_ifs <;> omega
  have h₃ : 2*m-1 ∈ q := by
    apply force 1 2 (by decide) (2*m-1) (2*m-1) _ (by omega) (by omega)
    intro x
    simp only [b size,c size,visible,indexOf]
    split_ifs <;> omega
  have h₄ : 3*m ∈ q := by
    apply force 1 2 (by decide) (2*m-2) (2*m-1) _ (by omega) (by omega)
    intro x
    simp only [b size,c size,visible,indexOf]
    split_ifs <;> omega
  have h₅ : 3*m+2 ∈ q := by
    apply force 1 2 (by decide) (2*m-1) (2*m) _ (by omega) (by omega)
    intro x
    simp only [b size,c size,visible,indexOf]
    split_ifs <;> omega
  let t : Finset ℕ := {1,2*m,2*m-1,3*m,3*m+2}
  have sub : t ⊆ q := by
    intro x hx
    simp only [t,mem_insert,mem_singleton] at hx
    rcases hx with z|z|z|z|z <;> subst x <;> assumption
  have card : t.card = 5 := by
    unfold t
    repeat rw [card_insert_of_notMem (by simp; omega)]
    simp
  exact (by omega : ¬ t.card ≤ q.card) (card_le_card sub)

theorem three_quarters {m : ℕ} {q : Finset ℕ} (hm : 3 ≤ m) (ok : separates m (m+1) q)
    (short : q.card ≤ 4) : 3*m+1 ∈ q := by
  have size : 2 ≤ m := by omega
  have sub : ∀ x ∈ q ∩ full m, x ≤ 4*m+1 :=
    fun _ hx => Nat.le_of_lt_succ (mem_range.mp (mem_inter.mp hx).2)
  have rev := reversed size (restrict ok) sub
  have h := quarter hm rev (card_image_le.trans ((card_le_card inter_subset_left).trans short))
  obtain ⟨x,hx,eq⟩ := mem_image.mp h
  have hi := sub x hx
  unfold flipAt at eq
  rw [show 3*m+1 = x by omega]
  exact (mem_inter.mp hx).1
end ExactCut
