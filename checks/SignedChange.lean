import CleanPeaches.Translation

open CleanPeaches

-- A new reading can reject an integer row before the other coefficients are known.
example : ¬ ∃ a : ℤ, 6 = 3 + a * (-6) := by
  rw [SignedEdit.compatible]
  decide

example : (∀ a : ℤ, 3 = 3 + a * 0) ∧ ¬ ∃ a : ℤ, 4 = 3 + a * 0 := by
  simp

-- The same finite board may admit different coefficients. One nonzero motion
-- makes the hidden sign observable, while a zero motion leaves the answers tied.
example (f : Bool → ℤ) (old : ℤ → ℤ) :
    CorpusReceipt.Decodes f (fun x ↦ old (f x) + (if x then 2 else -1) * (0 : ℤ))
      (fun _ ↦ ()) := by
  rw [SignedEdit.decodes_change f old (fun _ ↦ 0) (fun b ↦ if b then 2 else -1)]
  simp

example : ¬ CorpusReceipt.Decodes (fun _ : Bool ↦ ())
    (fun b ↦ (3 : ℤ) + (if b then 2 else -1) * (-1)) (fun _ ↦ ()) := by
  rw [SignedEdit.decodes_change (fun _ : Bool ↦ ()) (fun _ ↦ 3)
    (fun _ ↦ -1) (fun b ↦ if b then 2 else -1)]
  intro recover
  have impossible := recover true false rfl rfl
  norm_num at impossible

#print axioms CleanPeaches.SignedEdit.coordinate
#print axioms CleanPeaches.SignedEdit.identify
#print axioms CleanPeaches.SignedEdit.decodes_change
