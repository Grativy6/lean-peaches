import MissingPeach.Lists

/-!
# Least information and the threshold at two labels

"Least" compares observations by deterministic postprocessing. This is about
logical distinguishability, with no statistical assumptions on the inputs.
-/

namespace MissingPeach
open History

variable {A O : Type}

/-- The saved parity can be reconstructed from the survivors and the event alone. -/
theorem restore_parity (h : History A) :
    (if h.lost.isSome then !(parity h.after) else parity h.after) = parity h.before := by
  cases e : h.lost <;> simp [parity, before, after, e, parity_insert]

/-- **Least informative observation.** Any observation that both recovers
the survivors and detects deletion can simulate the complete parity view.
It need not itself be a summary of the original list. -/
theorem least_information (view : History A → O)
    (visible : Recovers view after) :
    Detects view lost ↔ Recovers view (observe parity) := by
  constructor
  · rintro ⟨detect, hd⟩
    obtain ⟨readList, hl⟩ := visible
    refine ⟨fun o => (readList o, if detect o then !(parity (readList o))
                                     else parity (readList o)), ?_⟩
    intro h
    simp only [hd, hl, observe, restore_parity]
  · rintro ⟨simulate, hs⟩
    refine ⟨fun o => checkBit false (simulate o), ?_⟩
    intro h
    change checkBit false (simulate (view h)) = h.lost.isSome
    rw [hs]
    exact checkBit_correct false h

/-- Parity reveals precisely the survivors and the event. -/
theorem same_parity_view_iff (h k : History A) :
    observe parity h = observe parity k ↔
      h.after = k.after ∧ h.lost.isSome = k.lost.isSome := by
  constructor
  · intro e
    exact ⟨congrArg Prod.fst e, (recovers_iff _ _).mp (parity_detects A) _ _ e⟩
  · rintro ⟨s, ev⟩
    refine Prod.ext s (show parity h.before = parity k.before from ?_)
    rw [← restore_parity h, ← restore_parity k, s, ev]

/-- The global gap is present for *every* valid Boolean detector on any
universe with two distinct labels, and impossible otherwise. -/
theorem bit_gap_iff_two_labels {tag : List A → Bool} (d : Detects (observe tag) lost) :
    ¬ Identifies (observe tag) lost ↔ ∃ a b : A, a ≠ b := by
  constructor
  · intro noId
    obtain ⟨_, _, _, a, b, _, _, _, ne⟩ :=
      (detection_gap_iff _ _).mp ⟨d, noId⟩
    exact ⟨a, b, ne⟩
  · rintro ⟨a, b, ne⟩
    let h := dropHead a [] .nil (by simp)
    obtain ⟨k, same, ek⟩ := (possible_iff_absent d h rfl b).mpr (by simp [h, after, dropHead])
    exact ((detection_gap_iff _ _).mpr
      ⟨(detects_iff _ _).mp d, h, k, a, b, same.symm, rfl, ek, ne⟩).2

end MissingPeach
