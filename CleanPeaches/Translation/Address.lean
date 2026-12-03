module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.Set.Basic
import Mathlib.Tactic

@[expose] public section

namespace CleanPeaches.Address

variable {G V : Type*} [AddGroup G]

/-- Invert the address of an observed slice. The value travels with the matched address. -/
theorem old_at_new (old new : G → V) (shift atNew : G)
    (matched : ∀ w, old w = new (w + shift)) : new atNew = old (atNew - shift) := by
  simpa using (matched (atNew - shift)).symm

/-- The samples alone leave two possible masses when the required old slot is missing. -/
theorem missing_old_slot (sampled : Set G) (shift atNew : G) (missing : atNew - shift ∉ sampled) :
    ∃ old₀ old₁ : G → ℕ, (∀ w ∈ sampled, old₀ w = old₁ w) ∧
      old₀ (atNew - shift) ≠ old₁ (atNew - shift) := by
  classical
  refine ⟨fun _ ↦ 0, fun w ↦ if w = atNew - shift then 1 else 0, ?_, by simp⟩
  intro w hw
  have h : w ≠ atNew - shift := fun eq ↦ missing (eq ▸ hw)
  simp [h]

end CleanPeaches.Address
