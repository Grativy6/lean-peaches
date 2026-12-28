import ImageForm
import FourSigns
import ConicClock
import WallTimes
import TimeBoxes
import ClockFaces
import ThreeKnots
import FourY
import ThreeX
import Secants
import Parabola
import FewValues
import PickEvents
import BowForm
import Cap
import BandTable
import SwapY
import FourRivals
import TileChoice
import AllFour
import FineWindows
import OneAway
import Survival
import ExactCell
import FarSide
import Landmarks
import Layouts
import FieldTest
import Winners
import EllipseTest
import Escapes
import EscapesII
import EscapesIII
import EscapesIV
import FiftyTwo
import ThreeMarks
noncomputable section
namespace ThirdObserver
open ClockAlgebra ClockRank Crossings ImageForm FourSigns ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable SwapY FourRivals TileChoice AllFour FineWindows OneAway Survival ExactCell FarSide Landmarks Layouts FieldTest Winners EllipseTest Escapes EscapesII EscapesIII EscapesIV FiftyTwo ThreeMarks
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192




-- Each mask supplies X labels only. Y1 through Y4 stay fixed.
def Trio (x y z : Nat) :=
  x ∈ designs ∧ y ∈ designs ∧ z ∈ designs ∧
  x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
  ¬Wins x ∧ ¬Wins y ∧ ¬Wins z ∧
  ¬Wins (x ||| y) ∧ ¬Wins (x ||| z) ∧ ¬Wins (y ||| z) ∧
  Wins (x ||| y ||| z)

theorem pooling_law (x y : Nat) (w : K) :
    Pick (x ||| y) w ↔ Pick x w ∨ Pick y w :=
  ⟨union_law x y w,fun h => h.elim (include_law (left_law x y) w) (include_law (right_law x y) w)⟩

theorem restrict_law (x y : Nat) (s : Layouts.subset x y=true) (f : Defeat y) : Defeat x := by
  obtain ⟨p,q,d,h⟩ := f
  exact ⟨p,q,d,less_law s h⟩

theorem six_law :
    Defeat a ∧ Defeat b ∧ Defeat c ∧ Defeat (a ||| b) ∧ Defeat (a ||| c) ∧ Defeat (b ||| c) := by
  have ab := restrict_law (a ||| b) 255 (by decide) escape18_law
  have ac := restrict_law (a ||| c) 383 (by decide) escape19_law
  have bc := restrict_law (b ||| c) 495 (by decide) escape21_law
  exact ⟨restrict_law a _ (left_law a b) ab,restrict_law b _ (right_law a b) ab,
    restrict_law c _ (right_law a c) ac,ab,ac,bc⟩

theorem survivor_law : key ∈ designs ∧ Wins key ∧ Wins joined := by
  have h : Wins key := win19_law
  exact ⟨(sample_law _).mpr (by decide),h,more_law winner_law.2.1 h⟩

theorem unique_law (m : Nat) (design : m ∈ designs) (inside : Layouts.subset m joined=true) :
    Survival.Safe 12 (Pick m) Survival.FourY ↔ m=key := by
  constructor
  · intro win
    have h : m ∈ winners.filter (fun t => Layouts.subset t joined) := List.mem_filter.mpr
      (And.intro ((only_law m design).mp win) inside)
    rw [winner_law.1] at h
    exact List.mem_singleton.mp h
  intro e
  subst m
  exact survivor_law.2.1

theorem example_law : Trio a b c := by
  obtain ⟨A,B,C,AB,AC,BC⟩ := six_law
  exact ⟨(sample_law _).mpr (by decide),(sample_law _).mpr (by decide),(sample_law _).mpr (by decide),
    by decide,by decide,by decide,
    veto_law _ A,veto_law _ B,veto_law _ C,veto_law _ AB,veto_law _ AC,veto_law _ BC,survivor_law.2.2⟩

theorem cost_law (x y z : Nat) (ok : Trio x y z) : 7 ≤ weight (x ||| y ||| z) := by
  obtain ⟨i,j,k,ne,_,_,_,_,_,lost,_,_,win⟩ := ok
  obtain ⟨lo,hx⟩ := (sample_law _).mp i
  obtain ⟨hi,hy⟩ := (sample_law _).mp j
  have one := cap_law x y lo hi
  have two := cap_law _ _ one ((sample_law _).mp k).1
  have p : 5 < weight (x ||| y) := by
    by_cases h : x=x ||| y
    · have g : y ≠ x ||| y := by intro e;exact ne (h.trans e.symm)
      rw [←hy]
      exact grow_law y _ hi one (right_law _ _) g
    rw [←hx]
    exact grow_law x _ lo one (left_law _ _) h
  have change : x ||| y ≠ x ||| y ||| z := by intro e;exact lost (e.symm ▸ win)
  have f := grow_law _ _ one two (left_law _ _) change
  omega

theorem same_law (x y : Nat) (p q d : Q)
    (hx : Rival x p q d) (hy : Rival y p q d) : Rival (x ||| y) p q d := by
  refine ⟨hx.1,hx.2.1,?_,hx.2.2.2⟩
  intro w s
  rcases union_law x y w s.2 with i|j
  · exact hx.2.2.1 w ⟨s.1,i⟩
  exact hy.2.2.1 w ⟨s.1,j⟩

theorem incompatible_law (p q d : Q) :
    ¬(Rival (a ||| b) p q d ∧ Rival (a ||| c) p q d) ∧
    ¬(Rival (a ||| b) p q d ∧ Rival (b ||| c) p q d) ∧
    ¬(Rival (a ||| c) p q d ∧ Rival (b ||| c) p q d) := by
  have no : ¬Rival joined p q d := fun h => veto_law joined ⟨p,q,d,h⟩ survivor_law.2.2
  exact ⟨fun h => no (same_law (a ||| b) (a ||| c) p q d h.1 h.2),
    fun h => no (same_law (a ||| b) (b ||| c) p q d h.1 h.2),fun h => no (same_law (a ||| c) (b ||| c) p q d h.1 h.2)⟩

theorem minimum_law :
    (∃ x y z, Trio x y z ∧ weight (x ||| y ||| z)=7) ∧
    (∀ x y z, Trio x y z → 7 ≤ weight (x ||| y ||| z)) :=
  ⟨⟨a,b,c,example_law,by decide⟩,cost_law⟩
end ThirdObserver
