import clients.ResiduePrice
import Lean.Data.Json

/-! An optional readout of the period identity and weighted-tail enclosure.
All quantities are decimal integers or exact fractions encoded as JSON strings. -/

private def quotePair (args : List String) : Option Lean.Json := do
  let [left, right, start] := args | none
  let a ← left.toNat?
  let b ← right.toNat?
  let k ← start.toNat?
  guard (0 < a ∧ 0 < b ∧ 0 < k)
  let period := a.lcm b
  let mean := CleanPeaches.ResiduePairMoment.meanSquare a b
  let center := mean / k
  let radius := period * mean / ((k : Rat)*(k+1))
  return Lean.Json.mkObj [
    ("labels", Lean.toJson [toString a, toString b]),
    ("period", Lean.toJson (toString period)),
    ("mean_square", Lean.toJson (toString mean)),
    ("tail_from", Lean.toJson (toString k)),
    ("tail_center", Lean.toJson (toString center)),
    ("tail_radius", Lean.toJson (toString radius)),
    ("tail_lower", Lean.toJson (toString (max 0 (center-radius)))),
    ("tail_upper", Lean.toJson (toString (center+radius))),
    ("mean_theorem", Lean.toJson "CleanPeaches.ResiduePairMoment.period_sum"),
    ("tail_theorem", Lean.toJson "CleanPeaches.ResiduePairMoment.weighted_tail")]

def main (args : List String) : IO UInt32 := do
  match quotePair args with
  | some answer => IO.println answer.compress; return 0
  | none =>
    IO.eprintln "Usage: PairPrice.lean LABEL_A LABEL_B FIRST_TAIL_ADDRESS (positive integers)"
    return 2
