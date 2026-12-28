import Windows

namespace LastDigit
open Lean.Grind Std Guard Sweep BandCases
attribute [local instance] Lean.Grind.Ring.intCast
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

def r8to9Old :=
  deck (pairI 168807676060 (-17324129054))
    (pairI 168839996838 (-17310896742))
    (pairI 168918086248 (-17278943470))
    (pairI 168996250196 (-17246983732))
    (pairI 169028637842 (-17233748074))

def r8to9Fine :=
  deck (pairI 1688076760610 (-173241290550))
    (pairI 1688399968370 (-173108967410))
    (pairI 1689180862490 (-172789434710))
    (pairI 1689962501950 (-172469837310))
    (pairI 1690286378430 (-172337480750))

def r8to9Book :=
  book 10 r8to9Old r8to9Fine

def r8to9Calibration :=
  calB 100000000 10 125422460 1464281294940 4999687846600 8535492318420 9999700114850 r8to9Old r8to9Fine

theorem r8to9_grid : r8to9Calibration = true := by decide +kernel

theorem r8to9_frame : soundFile r8to9Fine := by
  unfold soundFile steady check5 convex positiveT bothI sideI
  exact ⟨⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩⟩

theorem r8to9_class : bothOK r8to9Fine 10 r8to9Book = true := by decide +kernel

theorem r8to9_count : size r8to9Book = 1024 ∧ total negativeLead r8to9Book = 1 := by decide +kernel

theorem r8to9_minimum : Price K r8to9Fine 10 r8to9Book :=
  price_law (answer_law r8to9_frame r8to9_class)

theorem r8to9_choose {u : Deck} (h : u ∈ r8to9Book) : Wins K r8to9Fine u ↔ negativeLead u = true :=
  exact_law r8to9_frame r8to9_class h

end LastDigit
