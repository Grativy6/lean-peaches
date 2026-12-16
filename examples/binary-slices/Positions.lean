import First

/-! Give each subset a numbered position. At least two spacings at
each end leave an extra step next to the empty and full subsets. -/
namespace BinarySlices
open Finset

variable {V : Type} {w : V → ℝ} {S A B : Finset V} {d : ℝ}

structure Spread (w : V → ℝ) (S : Finset V) (d : ℝ) : Prop where
  two : 2 ≤ S.card
  pos : 0 < d
  spaced : apart w S d
  large : ∀ i ∈ S, 2*d ≤ w i

noncomputable def below (w : V → ℝ) (S A : Finset V) :=
  S.powerset.filter fun B => mass w B < mass w A

variable [DecidableEq V]

def bonus (S A : Finset V) := if A = ∅ then (0:ℕ) else if A = S then 2 else 1

noncomputable def slot (w : V → ℝ) (S A : Finset V) :=
  (below w S A).card + bonus S A

noncomputable def shifted (w : V → ℝ) (S : Finset V) (d : ℝ) (A : Finset V) :=
  mass w A - (bonus S A : ℝ) * d

noncomputable def extra (w : V → ℝ) (S : Finset V) (d : ℝ) (A : Finset V) :=
  mass w A - (slot w S A : ℝ) * d

omit [DecidableEq V] in
theorem Spread.floor (h : Spread w S d) (a : A ⊆ S) (ne : A ≠ ∅) :
    2*d ≤ mass w A := by
  obtain ⟨x,hx⟩ := ne_empty_iff_nonempty.mp ne
  exact (h.large _ (a hx)).trans (single_le_sum (f := w)
    (fun i hi => by linarith [h.large i (a hi),h.pos]) hx)

theorem Spread.room (h : Spread w S d) (a : A ⊆ S) (ne : A ≠ S) :
    mass w A + 2*d ≤ mass w S := by
  have some : S \ A ≠ ∅ := ne_empty_iff_nonempty.mpr
    (sdiff_nonempty.mpr fun s => ne (Subset.antisymm a s))
  have lo := h.floor sdiff_subset some
  unfold mass at *
  linarith [sum_sdiff a (f := w)]

theorem Spread.shift (h : Spread w S d) (a : A ⊆ S) (b : B ⊆ S)
    (lt : mass w A < mass w B) :
    shifted w S d A + d ≤ shifted w S d B := by
  have strict : mass w A + d ≤ mass w B := by
    rcases h.spaced A a B b (fun eq => lt.ne (congrArg (mass w) eq)) with hi|hi
    · exact hi
    linarith [h.pos]
  have live : B ≠ ∅ := by
    rintro rfl
    have z : 0 ≤ mass w A := sum_nonneg fun i hi =>
      by linarith [h.large i (a hi),h.pos]
    simp [mass] at lt
    exact z.not_gt lt
  have small : A ≠ S := by
    rintro rfl
    by_cases eq : B = A
    · exact lt.ne (congrArg (mass w) eq.symm)
    linarith [h.room b eq,h.pos]
  unfold shifted bonus
  rw [ite_eq_right live]
  by_cases nil : A = ∅
  · subst A
    rw [ite_eq_left rfl,show mass w (∅ : Finset V) = 0 by simp [mass]]
    split
    · rename_i eq
      rw [eq]
      have m := lower_mass h.two h.pos h.spaced h.large
      have high := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h.two
      norm_num at high ⊢
      linarith [mul_le_mul_of_nonneg_right high h.pos.le,h.pos]
    norm_num
    linarith [h.floor b live]
  rw [ite_eq_right nil,ite_eq_right small]
  split
  · rename_i eq
    rw [eq]
    norm_num
    linarith [h.room a small]
  norm_num
  linarith

theorem Spread.extra_mono (h : Spread w S d) (a : A ⊆ S) (b : B ⊆ S)
    (le : mass w A ≤ mass w B) : extra w S d A ≤ extra w S d B := by
  by_cases eq : A=B
  · exact eq ▸ le_rfl
  have lt : mass w A < mass w B := by
    rcases h.spaced A a B b eq with ab|ab <;> linarith [h.pos]
  have sub : below w S A ⊆ below w S B := by
    intro T ht
    have r := mem_filter.mp ht
    exact mem_filter.mpr ⟨r.1,r.2.trans lt⟩
  let M := below w S B \ below w S A
  have fresh : B ∉ M := fun yes => lt_irrefl _ (mem_filter.mp (mem_sdiff.mp yes).1).2
  have inside (T : Finset V) (ht : T ∈ insert B M) :
      T ⊆ S ∧ mass w A ≤ mass w T ∧ mass w T ≤ mass w B := by
    rcases mem_insert.mp ht with rfl|r
    · exact ⟨b,le,le_rfl⟩
    obtain ⟨x,y⟩ := mem_sdiff.mp r
    have hit := mem_filter.mp x
    exact ⟨mem_powerset.mp hit.1,le_of_not_gt (fun l => y (mem_filter.mpr ⟨hit.1,l⟩)),hit.2.le⟩
  have order (U V' : Finset V) (u : U ⊆ S) (v : V' ⊆ S)
      (x : mass w U ≤ mass w V') : shifted w S d U ≤ shifted w S d V' := by
    by_cases same : U = V'
    · rw [same]
    have strict : mass w U < mass w V' := by
      rcases h.spaced _ u _ v same with y|y <;> linarith [h.pos]
    linarith [h.shift u v strict,h.pos]
  have wth := width (shifted w S d) (insert B M) d (shifted w S d A) (shifted w S d B)
    (insert_nonempty ..)
    (fun U hu W hw diff => by
      have u := (inside U hu).1
      have v := (inside W hw).1
      rcases h.spaced _ u _ v diff with x|x
      · exact Or.inl (h.shift u v (by linarith [h.pos]))
      · exact Or.inr (h.shift v u (by linarith [h.pos])))
    (fun T ht => order _ _ a (inside T ht).1 (inside T ht).2.1)
    (fun T ht => order _ _ (inside T ht).1 b (inside T ht).2.2)
  have card : (M.card : ℝ) + (below w S A).card = (below w S B).card := by
    exact_mod_cast card_sdiff_add_card_eq_card sub
  rw [card_insert_of_notMem fresh,Nat.cast_add,Nat.cast_one] at wth
  unfold shifted at wth
  simp only [extra,slot,Nat.cast_add]
  rw [← card]
  linarith

#print axioms Spread.extra_mono
end BinarySlices
