import Windows

namespace LastDigit
open Lean.Grind Std Guard Sweep BandCases
attribute [local instance] Lean.Grind.Ring.intCast
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

def r7to10Old :=
  deck (pairI 16880868596 (-1732371552))
    (pairI 16884074774 (-1731058938))
    (pairI 16891883024 (-1727863914))
    (pairI 16899522870 (-1724740126))
    (pairI 16902735430 (-1723427252))

def r7to10Fine :=
  deck (pairI 16880868597000 (-1732371553000))
    (pairI 16884074773000 (-1731058937000))
    (pairI 16891883025000 (-1727863915000))
    (pairI 16899522869000 (-1724740125000))
    (pairI 16902735431000 (-1723427253000))

def r7to10Book :=
  book 1000 r7to10Old r7to10Fine

def r7to10Calibration :=
  calB 10000000 1000 45882792291 1498291260676 5033357318844 8489302964155 9941682797583 r7to10Old r7to10Fine

theorem r7to10_grid : r7to10Calibration = true := by decide +kernel

theorem r7to10_frame : soundFile r7to10Fine := by
  unfold soundFile steady check5 convex positiveT bothI sideI
  exact ⟨⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩⟩

theorem r7to10_class : bothOK r7to10Fine 10 r7to10Book = true := by decide +kernel

theorem r7to10_count : size r7to10Book = 1024 ∧ total negativeLead r7to10Book = 1 := by decide +kernel

theorem r7to10_minimum : Price K r7to10Fine 10 r7to10Book :=
  price_law (answer_law r7to10_frame r7to10_class)

theorem r7to10_choose {u : Deck} (h : u ∈ r7to10Book) : Wins K r7to10Fine u ↔ negativeLead u = true :=
  exact_law r7to10_frame r7to10_class h

end LastDigit
