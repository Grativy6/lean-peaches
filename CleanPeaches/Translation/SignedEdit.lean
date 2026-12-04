module

public import CleanPeaches.Ledger
public import CleanPeaches.Translation.AnswerMap
import Mathlib.Tactic

/-! One changed coordinate measures the signed coefficient on that coordinate. -/

@[expose] public section

namespace CleanPeaches.SignedEdit

variable {ι R V G X Y A : Type*}

private theorem sum_edit [Fintype ι] [DecidableEq ι] [AddCommGroup G]
    (term : ι → V → G) (v : ι → V) (i : ι) (next : V) :
    (∑ j, term j (Function.update v i next j)) - (∑ j, term j (v j)) =
      term i next - term i (v i) := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Function.update_of_ne hji]
  · simp

/-- A one-coordinate edit tests the coefficient with its sign intact. -/
theorem coordinate [Fintype ι] [DecidableEq ι] [Ring R]
    (r v : ι → R) (i : ι) (next : R) :
    rowSum r (Function.update v i next) - rowSum r v = r i * (next - v i) := by
  simpa only [rowSum, smul_eq_mul, mul_sub] using
    sum_edit (fun j x ↦ r j * x) v i next

/-- Editing the coefficient instead measures the fixed coordinate on its right. -/
theorem coefficient [Fintype ι] [DecidableEq ι] [Ring R]
    (r v : ι → R) (i : ι) (next : R) :
    rowSum (Function.update r i next) v - rowSum r v = (next - r i) * v i := by
  simpa only [rowSum, smul_eq_mul, sub_mul] using
    sum_edit (fun j x ↦ x * v j) r i next

/-- This tests consistency with an integer coefficient from the two readings alone. -/
theorem compatible (old displacement after : ℤ) :
    (∃ a : ℤ, after = old + a * displacement) ↔ displacement ∣ after - old := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, by ring⟩
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rw [mul_comm a]
    omega

/-- At a fixed reading, a nonzero move separates exactly the distinct coefficients. -/
theorem same_change (old displacement a b : ℤ) :
    old + a * displacement = old + b * displacement ↔ displacement = 0 ∨ a = b := by
  constructor
  · intro h
    by_cases hd : displacement = 0
    · exact Or.inl hd
    · exact Or.inr (mul_right_cancel₀ hd (add_left_cancel h))
  · rintro (rfl | rfl) <;> simp

/-- A proposed integer coefficient fits a measured nonzero edit precisely when it
equals the coefficient in the original row. The other entries may stay hidden. -/
theorem identify [Fintype ι] [DecidableEq ι] (r v : ι → ℤ) (i : ι) (next a : ℤ)
    (moved : next ≠ v i) :
    rowSum r (Function.update v i next) = rowSum r v + a * (next - v i) ↔ r i = a := by
  have law := coordinate r v i next
  have actual : rowSum r (Function.update v i next) = rowSum r v + r i * (next - v i) := by
    omega
  rw [actual, same_change]
  simp [sub_ne_zero.mpr moved]

/-- On a board with varying edits, a receipt needs to distinguish slopes only on
retained readings where the displacement is nonzero. -/
theorem decodes_change (reading : X → Y) (old displacement : Y → ℤ)
    (slope : X → ℤ) (receipt : X → A) :
    CorpusReceipt.Decodes reading
      (fun x ↦ old (reading x) + slope x * displacement (reading x)) receipt ↔
    ∀ x y, reading x = reading y → receipt x = receipt y →
      displacement (reading x) = 0 ∨ slope x = slope y := by
  rw [CorpusReceipt.decodes_iff]
  constructor
  · intro h x y hr hp
    have equal := h x y hr hp
    rw [← hr] at equal
    exact (same_change ..).1 equal
  · intro h x y hr hp
    have sides := h x y hr hp
    simpa only [← hr] using (same_change (old (reading x)) _ _ _).2 sides

end CleanPeaches.SignedEdit
