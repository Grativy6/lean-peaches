import Windows

namespace LastDigit
open Lean.Grind Std Guard Sweep BandCases
attribute [local instance] Lean.Grind.Ring.intCast
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

def r10to11Old :=
  deck (pairI 16880895341022 (-1732360602256))
    (pairI 16884573122074 (-1730854948120))
    (pairI 16892326401470 (-1727682563884))
    (pairI 16899062208580 (-1724928415492))
    (pairI 16902736132750 (-1723426966260))

def r10to11Fine :=
  deck (pairI 168808953410226 (-17323606022570))
    (pairI 168845731220732 (-17308549481190))
    (pairI 168923264014710 (-17276825638850))
    (pairI 168990622085790 (-17249284154910))
    (pairI 169027361327508 (-17234269662610))

def r10to11Book :=
  book 10 r10to11Old r10to11Fine

def r10to11Calibration :=
  calB 10000000000 10 58000000000 1724000000000 5234000000000 8281000000000 9942000000000 r10to11Old r10to11Fine

theorem r10to11_grid : r10to11Calibration = true := by decide +kernel

theorem r10to11_frame : soundFile r10to11Fine := by
  unfold soundFile steady check5 convex positiveT bothI sideI
  exact ⟨⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩⟩

theorem r10to11_class : bothOK r10to11Fine 4 r10to11Book = true := by decide +kernel

theorem r10to11_count : size r10to11Book = 128 ∧ total negativeLead r10to11Book = 27 := by decide +kernel

theorem r10to11_minimum : Price K r10to11Fine 4 r10to11Book :=
  price_law (answer_law r10to11_frame r10to11_class)

theorem r10to11_choose {u : Deck} (h : u ∈ r10to11Book) : Wins K r10to11Fine u ↔ negativeLead u = true :=
  exact_law r10to11_frame r10to11_class h

end LastDigit
