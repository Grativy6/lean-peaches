module

public import CleanPeaches.Translation.Receipts
import Mathlib.Tactic

@[expose] public section

/-! What one named state can mean in a complete finite receipt. Work within one
numeric label, since distinct labels have independent cell-witness obligations. -/

open CleanPeaches.CorpusReceipt

namespace CleanPeaches.Quality.ReadingChoices

variable {I Y Z : Type*}

/-- All states use an eligible row and every outstanding decoder cell gets a witness. -/
def Covers (eligible missing : Finset Y) (f : I → Y) : Prop :=
  (∀ i, f i ∈ eligible) ∧ ∀ y ∈ missing, ∃ i, f i = y

/-- A completion can reuse any eligible row once it has covered the missing cells. -/
theorem cover_iff [Fintype I] (eligible missing : Finset Y) (within : missing ⊆ eligible) :
    (∃ f : I → Y, Covers eligible missing f) ↔
      missing.card ≤ Fintype.card I ∧ (Nonempty I → eligible.Nonempty) := by
  classical
  constructor
  · rintro ⟨f, allowed, filled⟩
    have sub : missing ⊆ Finset.univ.image f := by
      intro y hy
      obtain ⟨i, rfl⟩ := filled y hy
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    refine ⟨(Finset.card_le_card sub).trans ?_, ?_⟩
    · simpa using (Finset.card_image_le (s := Finset.univ) (f := f))
    · rintro ⟨i⟩
      exact ⟨f i, allowed i⟩
  · rintro ⟨capacity, nonempty⟩
    let reserve : ↥missing ↪ I := Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using capacity))
    let assign (i : I) : Y :=
      if hit : ∃ y : ↥missing, reserve y = i then hit.choose.val else (nonempty ⟨i⟩).choose
    refine ⟨assign, ?_, ?_⟩
    · intro i
      dsimp only [assign]
      split
      next h => exact within h.choose.property
      next _ => exact (nonempty ⟨i⟩).choose_spec
    · intro y hy
      let t : ↥missing := ⟨y, hy⟩
      have hit : ∃ z : ↥missing, reserve z = reserve t := ⟨t, rfl⟩
      refine ⟨reserve t, ?_⟩
      rw [show assign (reserve t) = hit.choose.val by simp only [assign, dite_eq_left hit]]
      exact congrArg Subtype.val (reserve.injective hit.choose_spec)

/-- None is the state being queried. The remaining n unknown states must still be able
to cover every outstanding row other than the one assigned to the query. -/
theorem possible_iff [DecidableEq Y] (eligible missing : Finset Y) (within : missing ⊆ eligible)
    (n : ℕ) (y : Y) :
    (∃ f : Option (Fin n) → Y, Covers eligible missing f ∧ f none = y) ↔
      y ∈ eligible ∧ (missing.erase y).card ≤ n := by
  constructor
  · rintro ⟨f, ⟨allowed, filled⟩, h⟩
    have rest : Covers eligible (missing.erase y) (fun i : Fin n ↦ f (some i)) := by
      refine ⟨fun i ↦ allowed (some i), ?_⟩
      intro z hz
      obtain ⟨i, hi⟩ := filled z (Finset.mem_of_mem_erase hz)
      cases i with
      | none => exact (Finset.ne_of_mem_erase hz (hi.symm.trans h)).elim
      | some i => exact ⟨i, hi⟩
    have cost := ((cover_iff (I := Fin n) eligible (missing.erase y)
      ((Finset.erase_subset _ _).trans within)).1 ⟨_, rest⟩).1
    exact ⟨h ▸ allowed none, by simpa using cost⟩
  · rintro ⟨allowed, room⟩
    obtain ⟨rest, hrest⟩ := (cover_iff (I := Fin n) eligible (missing.erase y)
      ((Finset.erase_subset _ _).trans within)).2 ⟨by simpa using room, fun _ ↦ ⟨y, allowed⟩⟩
    refine ⟨fun o ↦ o.elim y rest, ⟨?_, ?_⟩, rfl⟩
    · rintro (_ | i)
      · exact allowed
      · exact hrest.1 i
    · intro z hz
      by_cases same : z = y
      · exact ⟨none, same.symm⟩
      · obtain ⟨i, hi⟩ := hrest.2 z (Finset.mem_erase.mpr ⟨same, hz⟩)
        exact ⟨some i, hi⟩

/-- This is the branch the receiver computes. If there is a spare state, every eligible
row fits. At exact capacity the queried state has to witness an outstanding row. -/
theorem possible_iff_spare_or_missing [DecidableEq Y] (eligible missing : Finset Y)
    (within : missing ⊆ eligible) (n : ℕ) (capacity : missing.card ≤ n + 1) (y : Y) :
    (∃ f : Option (Fin n) → Y, Covers eligible missing f ∧ f none = y) ↔
      y ∈ eligible ∧ (missing.card < n + 1 ∨ y ∈ missing) := by
  rw [possible_iff eligible missing within n y]
  apply and_congr_right'
  by_cases hy : y ∈ missing
  · have count := Finset.card_erase_add_one hy
    exact ⟨fun _ ↦ Or.inr hy, fun _ ↦ by omega⟩
  · simp [hy]

/-- A zero-label state has two row names in its table, but the last assignment must
supply the remaining cell on reading twelve. -/
theorem last_state_iff (y : ℕ) :
    (∃ f : Option (Fin 0) → ℕ, Covers {7,12} {12} f ∧ f none = y) ↔ y = 12 := by
  rw [possible_iff_spare_or_missing _ _ (by decide) 0 (by decide) y]
  simp
  exact Or.inr

/-- Two different feasible readings may still give the same requested answer.
A receiver with no additional label can answer exactly iff every feasible pair agrees. -/
theorem answer_without_more_iff [DecidableEq Y] (eligible missing : Finset Y)
    (within : missing ⊆ eligible) (n : ℕ) (answer : Y → Z) :
    let World := {f : Option (Fin n) → Y // Covers eligible missing f}
    Decodes (fun _ : World ↦ ()) (fun w ↦ answer (w.val none)) (fun _ ↦ ()) ↔
      ∀ a ∈ eligible, (missing.erase a).card ≤ n → ∀ b ∈ eligible,
        (missing.erase b).card ≤ n → answer a = answer b := by
  dsimp only
  rw [decodes_iff]
  constructor
  · intro consistent a ha hna b hb hnb
    obtain ⟨f, hf, rfl⟩ := (possible_iff eligible missing within n a).2 ⟨ha, hna⟩
    obtain ⟨g, hg, rfl⟩ := (possible_iff eligible missing within n b).2 ⟨hb, hnb⟩
    exact consistent ⟨f, hf⟩ ⟨g, hg⟩ rfl rfl
  · intro agree a b _ _
    have ha := (possible_iff eligible missing within n (a.val none)).1 ⟨a.val, a.property, rfl⟩
    have hb := (possible_iff eligible missing within n (b.val none)).1 ⟨b.val, b.property, rfl⟩
    exact agree _ ha.1 ha.2 _ hb.1 hb.2

end CleanPeaches.Quality.ReadingChoices
