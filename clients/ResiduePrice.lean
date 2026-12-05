import Init.Data.Rat

namespace CleanPeaches.ResiduePairMoment

/-- For positive labels the proof in `period_sum` identifies this rational number
with their mean squared remainder difference. -/
def meanSquare (a b : Nat) : Rat :=
  (2 * (a : Rat)^2 + 2 * (b : Rat)^2 - 3 * a * b - (a.gcd b : Rat)^2) / 6

end CleanPeaches.ResiduePairMoment
