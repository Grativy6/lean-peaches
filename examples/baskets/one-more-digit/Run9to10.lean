import Windows

namespace LastDigit
open Lean.Grind Std Guard Sweep BandCases
attribute [local instance] Lean.Grind.Ring.intCast
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

def r9to10Old :=
  deck (pairI 1688076733132 (-173241301800))
    (pairI 1688400010524 (-173108950156))
    (pairI 1689180930960 (-172789406702))
    (pairI 1689962510546 (-172469833798))
    (pairI 1690286444638 (-172337453696))

def r9to10Fine :=
  deck (pairI 16880767331330 (-1732413018010))
    (pairI 16884000105230 (-1731089501550))
    (pairI 16891809309610 (-1727894067030))
    (pairI 16899625105450 (-1724698337970))
    (pairI 16902864446390 (-1723374536970))

def r9to10Book :=
  book 10 r9to10Old r9to10Fine

def r9to10Calibration :=
  calB 1000000000 10 927840 1464472218010 4999997710630 8535531182120 9999999385800 r9to10Old r9to10Fine

theorem r9to10_grid : r9to10Calibration = true := by decide +kernel

theorem r9to10_frame : soundFile r9to10Fine := by
  unfold soundFile steady check5 convex positiveT bothI sideI
  exact ⟨⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩⟩

theorem r9to10_class : bothOK r9to10Fine 10 r9to10Book = true := by decide +kernel

theorem r9to10_count : size r9to10Book = 1024 ∧ total negativeLead r9to10Book = 1 := by decide +kernel

theorem r9to10_minimum : Price K r9to10Fine 10 r9to10Book :=
  price_law (answer_law r9to10_frame r9to10_class)

theorem r9to10_choose {u : Deck} (h : u ∈ r9to10Book) : Wins K r9to10Fine u ↔ negativeLead u = true :=
  exact_law r9to10_frame r9to10_class h

end LastDigit
