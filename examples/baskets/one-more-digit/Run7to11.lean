import Windows

namespace LastDigit
open Lean.Grind Std Guard Sweep BandCases
attribute [local instance] Lean.Grind.Ring.intCast
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

def r7to11Old :=
  deck (pairI 16880868596 (-1732371552))
    (pairI 16884074774 (-1731058938))
    (pairI 16891883024 (-1727863914))
    (pairI 16899522870 (-1724740126))
    (pairI 16902735430 (-1723427252))

def r7to11Fine :=
  deck (pairI 168808685970000 (-17323715530000))
    (pairI 168840747730000 (-17310589370000))
    (pairI 168918830250000 (-17278639150000))
    (pairI 168995228690000 (-17247401250000))
    (pairI 169027354310000 (-17234272530000))

def r7to11Book :=
  book 10000 r7to11Old r7to11Fine

def r7to11Calibration :=
  calB 10000000 10000 45882792291 1498291260676 5033357318844 8489302964155 9941682797583 r7to11Old r7to11Fine

theorem r7to11_grid : r7to11Calibration = true := by decide +kernel

theorem r7to11_frame : soundFile r7to11Fine := by
  unfold soundFile steady check5 convex positiveT bothI sideI
  exact ⟨⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩⟩

theorem r7to11_class : bothOK r7to11Fine 5 r7to11Book = true := by decide +kernel

theorem r7to11_count : size r7to11Book = 1024 ∧ total negativeLead r7to11Book = 160 := by decide +kernel

theorem r7to11_minimum : Price K r7to11Fine 5 r7to11Book :=
  price_law (answer_law r7to11_frame r7to11_class)

theorem r7to11_choose {u : Deck} (h : u ∈ r7to11Book) : Wins K r7to11Fine u ↔ negativeLead u = true :=
  exact_law r7to11_frame r7to11_class h

end LastDigit
