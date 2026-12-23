import BandCost

namespace Stripes.Binary

/-- Keep the numeral check at the original natural-number operation.
    With the larger algebra imports, change the power instance at a
    variable depth before applying this certificate. -/
def correctAt (x d : ℕ) := squareForm x % 2^d=0

theorem checked_route : correctAt control precisionBits ∧
    plan control precisionBits lastWidth 64 route = true :=
  ⟨checked_square,checked_plan⟩

end Stripes.Binary
