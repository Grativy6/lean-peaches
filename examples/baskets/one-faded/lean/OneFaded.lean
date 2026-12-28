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
import AllFour
import FineWindows
import OneAway
import Bump
import FineRates
import NewClock
import FourKnots
import Survival
import FourByThree
noncomputable section
namespace OneFaded
open ClockAlgebra ClockRank Crossings FourSigns ImageForm ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable TileChoice SwapY FourRivals AllFour FineWindows OneAway Bump FineRates NewClock FourKnots Survival FourByThree
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192




theorem miss_law (n : Nat) (X Y : K → Prop) (a b : K) (le : a<b)
    (existsA : Agrees n originY originY base a) (existsB : Agrees n originY originY base b)
    (small : ∀ c, YWall c → Y c → c=a ∨ c=b) : ¬Decides n X Y := by
  intro got
  obtain ⟨s,sl,sh,sw⟩ := instant_law _ _ _ _ _ existsA
  obtain ⟨t,tl,th,tw⟩ := instant_law _ _ _ _ _ existsB
  have g := order_law _ parent_law.2.2 _ _ tl sh (by linarith)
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
  obtain ⟨r,v,f,h⟩ := straight_law _ _ ts (by decide) _ _ parent_law.2.2 parent_law.2.1
  have y := PickEvents.exact_law n _ _ _ _ _ base_law ts h
  let q := ThreeKnots.line originX base r v
  have proof (c : K) (u : YWall c) (k : Y c) : Agrees n originY q base c := by
    rcases small c u k with l|l
    · rw [l,←sw];exact y 0 (by decide)
    · rw [l,←tw];exact y 1 (by decide)
  have xs := (AllFour.all_law n X Y _ _ _ (complete_law n)).1
  have pair : RecordY n Y q base := ⟨proof 9 (by simp [YWall]),proof 11 (by simp [YWall]),
      proof 13 (by simp [YWall]),proof 15 (by simp [YWall])⟩
  have j := (got _ _ _ ⟨base_law,parent_law.2.1,f⟩ xs pair).2
  rw [outline_law,ThreeKnots.column_law] at j
  linarith

theorem limit_law (n : Nat) (X Y : K → Prop) (got : Decides n X Y) :
    (Y 9 ∨ Y 11) ∧ (Y 13 ∨ Y 15) := by
  obtain ⟨_,⟨i,j,k,l⟩⟩ := AllFour.all_law n X (fun _ => True) _ _ _ (complete_law n)
  constructor
  · by_contra! a
    apply miss_law n X Y 13 15 (by norm_num) (k trivial) (l trivial) _ got
    intro c wall item
    rcases wall with rfl|rfl|rfl|rfl <;> first | exact (a.1 item).elim | exact (a.2 item).elim | simp
  · by_contra! a
    apply miss_law n X Y 9 11 (by norm_num) (i trivial) (j trivial) _ got
    intro c wall item
    rcases wall with rfl|rfl|rfl|rfl <;> first | exact (a.1 item).elim | exact (a.2 item).elim | simp

theorem vertical_law (n : Nat) (X Y : K → Prop) (ok : Safe n X Y) : EveryY Y := by
  have a := (limit_law _ _ _ (ok.2 11)).1
  have b := (limit_law _ _ _ (ok.2 9)).1
  have c := (limit_law _ _ _ (ok.2 15)).2
  have d := (limit_law _ _ _ (ok.2 13)).2
  unfold cut at *
  exact ⟨a.elim And.left (fun h => (h.2 rfl).elim),b.elim (fun h => (h.2 rfl).elim) And.left,
    c.elim And.left (fun h => (h.2 rfl).elim),d.elim (fun h => (h.2 rfl).elim) And.left⟩

theorem two_law (n : Nat) (X Y : K → Prop) : ¬Decides n X (cut (cut Y 9) 11) := by
  intro z
  rcases (limit_law _ _ _ z).1 with h|h
  · exact h.1.2 rfl
  · exact h.2 rfl

theorem minimum_law (n : Nat) :
    (Safe n FiveX Survival.FourY ↔ 12≤n) ∧
    (∀ X Y, Safe n X Y → 12≤n ∧ NeedFive X ∧ EveryY Y) ∧
    ∀ X Y, ¬Decides n X (cut (cut Y 9) 11) :=
  ⟨nine_law n,fun X Y h => ⟨price_law n X Y h,FourByThree.horizontal_law n X Y h,OneFaded.vertical_law n X Y h⟩,
    fun X Y => two_law n X Y⟩
end OneFaded
