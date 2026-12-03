/-
The integer model below specializes the signed row and its return test from
CleanPeaches.Row. It also supplies an explicit rational probe for a cancelling row.
-/
module

public import CleanPeaches.Row
public import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

@[expose] public section

namespace CleanPeaches.IntegerRow

variable {ι : Type*}

/-- One whole number of bundles at this scale. -/
def Whole (q : ℚ) : Prop := ∃ n : ℤ, (n : ℚ) = q

/-- The question asked by the return test on an integer board. -/
def Returns (c : ℤ) (v : ι → ℤ) : Prop :=
  ∀ u : ℚ, Whole (u * c) → ∀ j, Whole (u * v j)

/-- Every signed row sends a passing coordinate test forward. -/
theorem forward [Fintype ι] (r v : ι → ℤ) (u : ℚ) (hu : ∀ j, Whole (u * v j)) :
    Whole (u * (rowSum r v : ℤ)) := by
  let O := (Int.castRingHom ℚ).range.toSubsemiring
  have hr (j) : (r j : ℚ) ∈ O := ⟨r j,rfl⟩
  have hrow : rowSum (fun j ↦ (r j : ℚ)) (fun j ↦ (v j : ℚ)) = (rowSum r v : ℤ) := by
    simp [rowSum]
  have h := row_implication O hr hrow hu
  rw [mul_comm] at h
  exact h

theorem reciprocal_iff {c : ℤ} (hc : c ≠ 0) (x : ℤ) :
    Whole ((1 / (c : ℚ)) * x) ↔ c ∣ x := by
  have hcq : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have eq : (x : ℚ) = c * n := by rw [hn]; field_simp
    exact_mod_cast eq
  · rintro ⟨n,rfl⟩
    refine ⟨n, ?_⟩
    push_cast
    field_simp

/-- For a nonzero reading the one-bundle probe suffices. If the reading cancelled,
a nonzero coordinate can still be tested at one half of that coordinate's reciprocal. -/
def probe (c x : ℤ) : ℚ := if c = 0 then 1 / (2 * (x : ℚ)) else 1 / c

theorem separating_probe {c x : ℤ} (bad : ¬c ∣ x) :
    Whole (probe c x * c) ∧ ¬ Whole (probe c x * x) := by
  by_cases hc : c = 0
  · subst c
    have hx : x ≠ 0 := by simpa using bad
    have hxq : (x : ℚ) ≠ 0 := by exact_mod_cast hx
    have half : probe 0 x * x = 1/2 := by
      simp only [probe, ite_true]
      field_simp
    refine ⟨⟨0,by simp⟩, ?_⟩
    rw [half]
    rintro ⟨n,hn⟩
    have hq : ((2*n : ℤ) : ℚ) = 1 := by push_cast; rw [hn]; norm_num
    have hi : 2*n = 1 := by exact_mod_cast hq
    omega
  · have hcq : (c : ℚ) ≠ 0 := by exact_mod_cast hc
    simp only [probe, ite_eq_right hc]
    exact ⟨⟨1,by simp [hcq]⟩, fun hw ↦ bad ((reciprocal_iff hc x).1 hw)⟩

/-- This includes empty columns, zero entries, and an output of zero by cancellation. -/
theorem returns_iff (c : ℤ) (v : ι → ℤ) : Returns c v ↔ ∀ j, c ∣ v j := by
  constructor
  · intro h j
    by_contra bad
    obtain ⟨passes,fails⟩ := separating_probe bad
    exact fails (h _ passes j)
  · intro h u
    rintro ⟨n,hn⟩ j
    obtain ⟨k,hk⟩ := h j
    refine ⟨n*k,?_⟩
    rw [hk, Int.cast_mul, Int.cast_mul, hn, mul_assoc]

end CleanPeaches.IntegerRow
