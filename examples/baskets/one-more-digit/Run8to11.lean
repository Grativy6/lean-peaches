import Windows

namespace LastDigit
open Lean.Grind Std Guard Sweep BandCases
attribute [local instance] Lean.Grind.Ring.intCast
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

def r8to11Old :=
  deck (pairI 168807676060 (-17324129054))
    (pairI 168839996838 (-17310896742))
    (pairI 168918086248 (-17278943470))
    (pairI 168996250196 (-17246983732))
    (pairI 169028637842 (-17233748074))

def r8to11Fine :=
  deck (pairI 168807676061000 (-17324129055000))
    (pairI 168839996837000 (-17310896741000))
    (pairI 168918086249000 (-17278943471000))
    (pairI 168996250195002 (-17246983731000))
    (pairI 169028637843000 (-17233748075000))

def r8to11Book :=
  book 1000 r8to11Old r8to11Fine

def r8to11Calibration :=
  calB 100000000 1000 125422460 1464281294940 4999687846600 8535492318420 9999700114850 r8to11Old r8to11Fine

theorem r8to11_grid : r8to11Calibration = true := by decide +kernel

theorem r8to11_frame : soundFile r8to11Fine := by
  unfold soundFile steady check5 convex positiveT bothI sideI
  exact ⟨⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩⟩

theorem r8to11_class : bothOK r8to11Fine 5 r8to11Book = true := by decide +kernel

theorem r8to11_count : size r8to11Book = 512 ∧ total negativeLead r8to11Book = 54 := by decide +kernel

theorem r8to11_minimum : Price K r8to11Fine 5 r8to11Book :=
  price_law (answer_law r8to11_frame r8to11_class)

theorem r8to11_choose {u : Deck} (h : u ∈ r8to11Book) : Wins K r8to11Fine u ↔ negativeLead u = true :=
  exact_law r8to11_frame r8to11_class h

end LastDigit
