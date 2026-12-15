import examples.spectral.Contact

/-! An edit to the last sign example. Use the checked Lean PEACHES
Contact module. The hypotheses are abstract evaluation maps as before.
At k = m+2 use x = 2^m and the actual unit -1. -/

namespace Workshop.AtTwo
open Peaches.Contact

variable {A R : Type*} [CommRing A] [CommRing R] [IsDomain R]

theorem shifted_sign
    (ev : ℕ → A →+* R) (z : ℕ → A)
    (onto : ∀ i, Function.Surjective (ev i))
    (kernel : ∀ i a, ev i a = 0 ↔ z i ∣ a)
    (sep : ∀ i j, i < j → ev j (z i) ≠ 0)
    (touch : ∀ i j, i < j → ∃ u : Rˣ, ev j (z i) = 2 * (u : R))
    (m : ℕ) (s : ℕ → R)
    (close : ∀ i ≤ m+2, (2 : R)^(m+2) ∣ s i - 2^m)
    (last : s (m+2) = 2^m) (r : ℕ) (hr : r ≤ m+2) (y : R) :
    (attainable ev s r (m+2) (2^m) y ↔ (2 : R)^r ∣ y) ∧
    (attainable ev s r (m+2) (-(2^m)) y ↔ (2 : R)^min r (m+1) ∣ y) := by
  have h := two_profiles ev z 2 onto kernel sep (by simpa using touch)
    (m+2) (m+1) ((2 : A)^m) s (-1) (by simpa [map_ofNat] using close) r hr y
  have move : (2 : R)^m + -(2^(m+1)) = -(2^m) := by ring
  simpa [last, move] using h

omit [IsDomain R] in
/-- For two slots use a projective swap instead. After setting the
first coordinate to zero, the second alone still ranges over the target. -/
theorem vertical (ev : ℕ → A →+* R) (onto : Function.Surjective (ev 1))
    (s y : R) (lift : A) (hl : ev 0 lift = s) :
    ∃ a b : A, ev 0 a + s * ev 0 b = 0 ∧ ev 1 b = y := by
  obtain ⟨b,hb⟩ := onto y
  exact ⟨-(lift*b), b, by simp [hl], hb⟩

#print axioms shifted_sign
#print axioms vertical

end Workshop.AtTwo
