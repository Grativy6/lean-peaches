import Windows

namespace LastDigit
open Lean.Grind Std Guard Sweep BandCases
attribute [local instance] Lean.Grind.Ring.intCast
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

def r9to11Old :=
  deck (pairI 1688076733132 (-173241301800))
    (pairI 1688400010524 (-173108950156))
    (pairI 1689180930960 (-172789406702))
    (pairI 1689962510546 (-172469833798))
    (pairI 1690286444638 (-172337453696))

def r9to11Fine :=
  deck (pairI 168807673313300 (-17324130180100))
    (pairI 168840001052300 (-17310895015500))
    (pairI 168918093096100 (-17278940670300))
    (pairI 168996251054500 (-17246983379700))
    (pairI 169028644463898 (-17233745369700))

def r9to11Book :=
  book 100 r9to11Old r9to11Fine

def r9to11Calibration :=
  calB 1000000000 100 927840 1464472218010 4999997710630 8535531182120 9999999385800 r9to11Old r9to11Fine

theorem r9to11_grid : r9to11Calibration = true := by decide +kernel

theorem r9to11_frame : soundFile r9to11Fine := by
  unfold soundFile steady check5 convex positiveT bothI sideI
  exact ⟨⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩⟩

theorem r9to11_class : bothOK r9to11Fine 6 r9to11Book = true := by decide +kernel

theorem r9to11_count : size r9to11Book = 512 ∧ total negativeLead r9to11Book = 39 := by decide +kernel

theorem r9to11_minimum : Price K r9to11Fine 6 r9to11Book :=
  price_law (answer_law r9to11_frame r9to11_class)

theorem r9to11_choose {u : Deck} (h : u ∈ r9to11Book) : Wins K r9to11Fine u ↔ negativeLead u = true :=
  exact_law r9to11_frame r9to11_class h

end LastDigit
