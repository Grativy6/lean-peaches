import Windows

namespace LastDigit
open Lean.Grind Std Guard Sweep BandCases
attribute [local instance] Lean.Grind.Ring.intCast
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

def r8to10Old :=
  deck (pairI 168807676060 (-17324129054))
    (pairI 168839996838 (-17310896742))
    (pairI 168918086248 (-17278943470))
    (pairI 168996250196 (-17246983732))
    (pairI 169028637842 (-17233748074))

def r8to10Fine :=
  deck (pairI 16880767606100 (-1732412905500))
    (pairI 16883999683700 (-1731089674100))
    (pairI 16891808624900 (-1727894347100))
    (pairI 16899625019500 (-1724698373100))
    (pairI 16902863784300 (-1723374807500))

def r8to10Book :=
  book 100 r8to10Old r8to10Fine

def r8to10Calibration :=
  calB 100000000 100 125422460 1464281294940 4999687846600 8535492318420 9999700114850 r8to10Old r8to10Fine

theorem r8to10_grid : r8to10Calibration = true := by decide +kernel

theorem r8to10_frame : soundFile r8to10Fine := by
  unfold soundFile steady check5 convex positiveT bothI sideI
  exact ⟨⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel⟩⟩

theorem r8to10_class : bothOK r8to10Fine 10 r8to10Book = true := by decide +kernel

theorem r8to10_count : size r8to10Book = 1024 ∧ total negativeLead r8to10Book = 1 := by decide +kernel

theorem r8to10_minimum : Price K r8to10Fine 10 r8to10Book :=
  price_law (answer_law r8to10_frame r8to10_class)

theorem r8to10_choose {u : Deck} (h : u ∈ r8to10Book) : Wins K r8to10Fine u ↔ negativeLead u = true :=
  exact_law r8to10_frame r8to10_class h

end LastDigit
