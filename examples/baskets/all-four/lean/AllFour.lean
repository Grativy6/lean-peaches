import FourSigns
import ImageForm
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
import TileChoice
import SwapY
import FourRivals
noncomputable section
namespace AllFour
open ClockAlgebra ClockRank Crossings FourSigns ImageForm ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable TileChoice SwapY FourRivals
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192




theorem all_law (n : Nat) (X Y : K → Prop) (p q d : Q) (all : AllEvents n p q d) :
    RecordX n X p d ∧ RecordY n Y q d := by
  obtain ⟨⟨a,b,c,e,f,g,h,j⟩,i,k,l,s,t,u,v⟩ := all
  refine ⟨?_,fun _ => f,fun _ => g,fun _ => h,fun _ => j⟩
  intro w input
  rcases input.1 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

theorem places_law (n : Nat) (X Y : K → Prop) (got : Decides n X Y) : 8≤n := by
  apply (ClockFaces.minimal_law n).2.mp
  intro p q d ok all
  obtain ⟨i,j⟩ := all_law n X Y p q d all
  exact got p q d ok i j

theorem horizontal_law (n : Nat) (X Y : K → Prop) (got : Decides n X Y) : Three X := by
  apply sorted_law
  intro a b ua ub lt
  obtain ⟨xs,ys⟩ := all_law n (fun _ => True) Y _ _ _ (complete_law n)
  obtain ⟨s,sl,sh,sw⟩ := instant_law _ _ _ _ _ (xs a ⟨ua,trivial⟩)
  obtain ⟨t,tl,th,tw⟩ := instant_law _ _ _ _ _ (xs b ⟨ub,trivial⟩)
  have g := order_law _ parent_law.2.1 _ _ tl sh (by linarith)
  let z : Nat → K := fun i => if i=0 then s else t
  have ts : Times 2 z := by
    constructor
    · intro i _
      unfold z
      split <;> constructor <;> assumption
    · intro i j h k
      have hi : i=0 := by omega
      have hj : j=1 := by omega
      subst i;subst j;exact g
  obtain ⟨r,v,f,h⟩ := straight_law _ _ ts (by decide) _ _ parent_law.2.1 parent_law.2.2
  have y := PickEvents.exact_law n _ _ _ _ _ base_law ts h
  have u : Agrees n originX (ThreeKnots.line originY base r v) base a := by
    rw [←sw];exact y 0 (by decide)
  have w : Agrees n originX (ThreeKnots.line originY base r v) base b := by
    rw [←tw];exact y 1 (by decide)
  by_contra bad
  have record : RecordX n X (ThreeKnots.line originY base r v) base := by
    intro m use
    by_cases ma : m=a
    · rwa [ma]
    by_cases mb : m=b
    · rwa [mb]
    exact (bad ⟨m,use,ma,mb⟩).elim
  have x := (got _ _ _ ⟨base_law,f,parent_law.2.2⟩ record ys).2
  rw [outline_law,ThreeKnots.row_law] at x
  linarith

theorem vertical_law (n : Nat) (k : n≤11) (X Y : K → Prop) (got : Decides n X Y) : EveryY Y := by
  have h := places_law n X Y got
  have x : RecordX n X altX altD := fun w g => altXMatches_law n h k w g.1
  have reject (q : Q) (z : Allowed altX q altD ∧ Oval altX q altD) (m : RecordY n Y q altD) : False :=
    lt_asymm (got _ _ _ z.1 x m).2 z.2.2
  refine ⟨?_,?_,?_,?_⟩
  · by_contra j
    obtain ⟨a,b,c⟩ := omit9Matches_law n h k
    exact reject _ omit9_law ⟨fun u => (j u).elim,fun _ => a,fun _ => b,fun _ => c⟩
  · by_contra j
    obtain ⟨a,b,c⟩ := omit11Matches_law n h k
    exact reject _ omit11_law ⟨fun _ => a,fun u => (j u).elim,fun _ => b,fun _ => c⟩
  · by_contra j
    obtain ⟨a,b,c⟩ := omit13Matches_law n h k
    exact reject _ omit13_law ⟨fun _ => a,fun _ => b,fun u => (j u).elim,fun _ => c⟩
  · by_contra j
    obtain ⟨a,b,c⟩ := omit15Matches_law n h k
    exact reject _ omit15_law ⟨fun _ => a,fun _ => b,fun _ => c,fun u => (j u).elim⟩

theorem classify_law (n : Nat) (k : n≤11) (X Y : K → Prop) :
    Decides n X Y ↔ 8≤n ∧ Three X ∧ EveryY Y :=
  ⟨fun h => ⟨places_law _ _ _ h,horizontal_law _ _ _ h,vertical_law _ k _ _ h⟩,
    fun h => enough_law n h.1 X Y h.2.1 h.2.2⟩
end AllFour
