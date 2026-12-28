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
noncomputable section
namespace FiftyTwo
open ClockAlgebra ClockRank Crossings ImageForm FourSigns ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable SwapY FourRivals TileChoice AllFour FineWindows OneAway Survival ExactCell FarSide Landmarks Layouts FieldTest Winners EllipseTest Escapes EscapesII EscapesIII EscapesIV
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192




theorem negatives_law (m : Nat) (mem : m∈maximal) : Defeat m := by
  simp only [maximal,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact escape1_law
  · exact escape2_law
  · exact escape3_law
  · exact escape4_law
  · exact escape5_law
  · exact escape6_law
  · exact escape7_law
  · exact escape8_law
  · exact escape9_law
  · exact escape10_law
  · exact escape11_law
  · exact escape12_law
  · exact escape13_law
  · exact escape14_law
  · exact escape15_law
  · exact escape16_law
  · exact escape17_law
  · exact escape18_law
  · exact escape19_law
  · exact escape20_law
  · exact escape21_law
  · exact escape22_law
  · exact escape23_law
  · exact escape24_law
  · exact escape25_law
  · exact escape26_law
  · exact escape27_law
  · exact escape28_law
  · exact escape29_law
  · exact escape30_law
  · exact escape31_law

theorem above_law (m : Nat) (h : containsWinner m=true) : Wins m := by
  obtain ⟨s,t,u⟩ := List.any_eq_true.mp h
  exact more_law u (winners_law s t)

theorem below_law (m : Nat) (h : covered m=true) : Defeat m := by
  obtain ⟨s,t,u⟩ := List.any_eq_true.mp h
  obtain ⟨p,q,d,c⟩ := negatives_law s t
  exact ⟨p,q,d,less_law u c⟩

theorem entire_law (m : Nat) (h : m<2048) :
    (Wins m ↔ containsWinner m=true) ∧ (¬Wins m ↔ covered m=true) ∧
    (¬Wins m ↔ Defeat m) := by
  rcases partition_law m h with pass|miss
  · have ok := above_law _ pass
    have z : ¬ Defeat m := fun e => veto_law m e ok
    have u : ¬ covered m=true := fun e => z (below_law _ e)
    exact ⟨⟨fun _ => pass,fun _ => ok⟩,
      ⟨fun f => (f ok).elim, fun e => (u e).elim⟩,
      ⟨fun f => (f ok).elim, veto_law _⟩⟩
  have bad := below_law _ miss
  have ng := veto_law _ bad
  exact ⟨⟨fun g => (ng g).elim,above_law m⟩,
    ⟨fun _ => miss,fun _ => ng⟩,⟨fun _ => bad,veto_law _⟩⟩

theorem only_law (m : Nat) (h : m∈designs) :
    Survival.Safe 12 (Pick m) Survival.FourY ↔ m∈winners := by
  obtain ⟨lo,w⟩ := (sample_law m).mp h
  exact (entire_law m lo).1.trans (fifth_law m lo w)

theorem count_law (test : Nat → Bool)
    (correct : ∀ m, m∈designs → (test m=true ↔ Wins m)) :
    (designs.filter test).length=52 := by
  have same : designs.filter test=designs.filter containsWinner := by
    apply List.filter_congr
    intro m h
    have lo := ((sample_law m).mp h).1
    exact Bool.eq_iff_iff.mpr ((correct _ h).trans (entire_law _ lo).1)
  rw [same]
  exact totals_law.2.1

theorem classification_law :
    designs.Nodup ∧ designs.length=462 ∧ winners.Nodup ∧ winners.length=52 ∧
    (∀ m, m∈designs → (Survival.Safe 12 (Pick m) Survival.FourY ↔ m∈winners)) ∧
    (∀ m, m∈designs → (m∉winners → Defeat m)) ∧
    (designs.filter covered).length=410 ∧
    (winners.filter (subset 16)).length=17 ∧ (winners.filter (subset 1024)).length=42 := by
  refine ⟨distinct_law,totals_law.1,table_law.2.1,table_law.1,only_law,?_,
    totals_law.2.2,frequencies_law⟩
  intro m h miss
  exact (entire_law m ((sample_law _).mp h).1).2.2.mp (fun p => miss ((only_law _ h).mp p))
end FiftyTwo
