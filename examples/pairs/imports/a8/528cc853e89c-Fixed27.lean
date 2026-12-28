import Distance27

namespace Window.Rivals
open Window.Amp

def first : List ℕ := [20,21,22,23,24,25,26,27,28]
def second := 29::first
def reference (m : ℕ) : ℤ :=
  if m≤27 then (2:ℤ)^(27-m) else shade 7 (m-27)
def shows (m x : ℕ) := 420*x%m

-- The panels begin with moduli 20 through 28 or 29. Their specified
-- reference values and interval are those of the original tests.
theorem size_rule (x : ℕ) : Near 7 27 x ↔ permitted x := by
  rw [width_rule (by decide) (by decide)]
  have a : top 7 27=888030 := by decide +kernel
  rw [a,fare.2.2.1]
  rfl

theorem first_spans (x : ℕ) :
    Near 7 27 x ∧ Agrees 7 27 x 1 ↔ permitted x ∧ same first x truth := by
  rw [size_rule,exact_record (by decide),spaced,twice_passes.1,
    show spacing 7 27 1 = stride first by decide +kernel]
  rfl

theorem second_spans (x : ℕ) :
    Near 7 27 x ∧ Agrees 7 27 x 2 ↔ permitted x ∧ same second x truth := by
  rw [size_rule,exact_record (by decide),spaced,twice_passes.1,
    show spacing 7 27 2 = stride second by decide +kernel]
  rfl

theorem anchors (m : ℕ) (lo : 20≤m) (hi : m≤34) :
    ((420:ℤ)*truth) % m = (420*reference m) % m := by
  interval_cases m <;> decide +kernel

theorem reveal : reference 29= -4 ∧ shows 29 truth=2 ∧ shows 29 989614=20 := by
  decide +kernel

end Window.Rivals
