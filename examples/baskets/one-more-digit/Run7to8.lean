import Windows

namespace LastDigit
open Lean.Grind Std Guard Sweep BandCases
attribute [local instance] Lean.Grind.Ring.intCast
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

def r7to8Old :=
  deck (pairI 16880868596 (-1732371552))
    (pairI 16884074774 (-1731058938))
    (pairI 16891883024 (-1727863914))
    (pairI 16899522870 (-1724740126))
    (pairI 16902735430 (-1723427252))

def r7to8Fine :=
  deck (pairI 168808685970 (-17323715530))
    (pairI 168840747730 (-17310589370))
    (pairI 168918830250 (-17278639150))
    (pairI 168995228690 (-17247401250))
    (pairI 169027354310 (-17234272530))

def r7to8Book :=
  book 10 r7to8Old r7to8Fine

def r7to8Calibration :=
  calB 10000000 10 45882792291 1498291260676 5033357318844 8489302964155 9941682797583 r7to8Old r7to8Fine

theorem r7to8_grid : r7to8Calibration = true := by decide +kernel

theorem r7to8_frame : soundFile r7to8Fine := by
  unfold soundFile steady check5 convex positiveT bothI sideI
  exact ⟨⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩⟩

theorem r7to8_class : bothOK r7to8Fine 10 r7to8Book = true := by decide +kernel

theorem r7to8_count : size r7to8Book = 1024 ∧ total negativeLead r7to8Book = 1 := by decide +kernel

theorem r7to8_minimum : Price K r7to8Fine 10 r7to8Book :=
  price_law (answer_law r7to8_frame r7to8_class)

theorem r7to8_choose {u : Deck} (h : u ∈ r7to8Book) : Wins K r7to8Fine u ↔ negativeLead u = true :=
  exact_law r7to8_frame r7to8_class h

end LastDigit
