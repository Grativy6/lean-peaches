module

public import CleanPeaches.Translation.Receipts

@[expose] public section

namespace CleanPeaches.CorpusReceipt

variable {X Y Z W A : Type*}

/-- A receiver who knows the retained reading and original answer can apply a declared
answer map at that reading. The answer map may merge several original answers. -/
theorem translate_answer (f : X → Y) (g : X → Z) (r : X → A) (translate : Y → Z → W)
    (h : Decodes f g r) : Decodes f (fun x ↦ translate (f x) (g x)) r := by
  apply (decodes_iff ..).2
  intro x x' hf hr
  rw [hf, (decodes_iff ..).1 h x x' hf hr]

/-- A reverse answer is earned if the declared map separates the reachable answers
at each retained reading. No global inverse on all possible spellings is required. -/
theorem return_answer (f : X → Y) (g : X → Z) (r : X → A) (translate : Y → Z → W)
    (separates : ∀ x x', f x = f x' →
      translate (f x) (g x) = translate (f x') (g x') → g x = g x')
    (h : Decodes f (fun x ↦ translate (f x) (g x)) r) : Decodes f g r := by
  apply (decodes_iff ..).2
  intro x x' hf hr
  exact separates x x' hf ((decodes_iff ..).1 h x x' hf hr)

end CleanPeaches.CorpusReceipt
