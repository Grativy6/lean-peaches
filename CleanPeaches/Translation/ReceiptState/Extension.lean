module

public import CleanPeaches.Translation.ReceiptState.Packet

@[expose] public section

namespace ReceiptLab

abbrev Cell (p : Packet) := Σ y : Reading p, Fin p.decoder[y].answers_in_label_order.size

/-- Fresh states indexed by decoder cells carry the label of that cell. -/
def extendedLabel (p : Packet) : State p ⊕ Cell p → ℕ :=
  Sum.elim (fun i ↦ p.receipts[i].label) (fun cell ↦ cell.2.val)

/-- A partial roster can be extended by at most one additional witness per cell.
Existing states retain their names, readings and labels. The decoder stays fixed. -/
theorem visible_iff_extends (p : Packet) (f : Assignment p) :
    Visible p f ↔ ∃ g : State p ⊕ Cell p → Reading p,
      (∀ i, g (.inl i) = f i) ∧
      (∀ i, Agrees p.receipts[i].reading p.decoder[g (.inl i)].reading) ∧
      (∀ s, extendedLabel p s < p.decoder[g s].answers_in_label_order.size) ∧
      ∀ y : Reading p, ∀ k : Fin p.decoder[y].answers_in_label_order.size,
        ∃ s, g s = y ∧ extendedLabel p s = k.val := by
  constructor
  · intro visible
    refine ⟨Sum.elim f (fun cell ↦ cell.1), fun _ ↦ rfl, fun i ↦ (visible i).1, ?_, ?_⟩
    · intro s
      cases s with
      | inl i => exact (visible i).2
      | inr cell => exact cell.2.isLt
    · intro y k
      exact ⟨.inr ⟨y, k⟩, rfl, rfl⟩
  · rintro ⟨g, same, agrees, eligible, _⟩
    have restriction : (fun i ↦ g (.inl i)) = f := funext same
    subst f
    exact fun i ↦ ⟨agrees i, eligible (.inl i)⟩

end ReceiptLab
