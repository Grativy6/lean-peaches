import Windows

namespace LastDigit
open Lean.Grind Std Guard Sweep BandCases
attribute [local instance] Lean.Grind.Ring.intCast
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

def r7to9Old :=
  deck (pairI 16880868596 (-1732371552))
    (pairI 16884074774 (-1731058938))
    (pairI 16891883024 (-1727863914))
    (pairI 16899522870 (-1724740126))
    (pairI 16902735430 (-1723427252))

def r7to9Fine :=
  deck (pairI 1688086859700 (-173237155300))
    (pairI 1688407477300 (-173105893700))
    (pairI 1689188302500 (-172786391500))
    (pairI 1689952286900 (-172474012500))
    (pairI 1690273543100 (-172342725300))

def r7to9Book :=
  book 100 r7to9Old r7to9Fine

def r7to9Calibration :=
  calB 10000000 100 45882792291 1498291260676 5033357318844 8489302964155 9941682797583 r7to9Old r7to9Fine

theorem r7to9_grid : r7to9Calibration = true := by decide +kernel

theorem r7to9_frame : soundFile r7to9Fine := by
  unfold soundFile steady check5 convex positiveT bothI sideI
  exact ⟨⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩⟩

theorem r7to9_class : bothOK r7to9Fine 10 r7to9Book = true := by decide +kernel

theorem r7to9_count : size r7to9Book = 1024 ∧ total negativeLead r7to9Book = 1 := by decide +kernel

theorem r7to9_minimum : Price K r7to9Fine 10 r7to9Book :=
  price_law (answer_law r7to9_frame r7to9_class)

theorem r7to9_choose {u : Deck} (h : u ∈ r7to9Book) : Wins K r7to9Fine u ↔ negativeLead u = true :=
  exact_law r7to9_frame r7to9_class h

end LastDigit
