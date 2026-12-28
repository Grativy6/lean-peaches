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
noncomputable section
namespace HardCases
open ClockAlgebra ClockRank Crossings ImageForm FourSigns ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable SwapY FourRivals TileChoice AllFour FineWindows OneAway Survival ExactCell FarSide Landmarks Layouts FieldTest Winners EllipseTest Escapes EscapesII EscapesIII EscapesIV FiftyTwo
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192




def KeepsThree (m : Nat) :=
  ∀ v : K, TileChoice.Three (cut (Pick m) v)

theorem triple_law (m : Nat) (member : m∈privateRows) : KeepsThree m := by
  simp only [privateRows,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact remove_law _ _ _ _ _ (select1_law 647 (by decide)) (select2_law 647 (by decide)) (select3_law 647 (by decide)) (select8_law 647 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  · exact remove_law _ _ _ _ _ (select1_law 1159 (by decide)) (select2_law 1159 (by decide)) (select3_law 1159 (by decide)) (select8_law 1159 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  · exact remove_law _ _ _ _ _ (select1_law 1543 (by decide)) (select2_law 1543 (by decide)) (select3_law 1543 (by decide)) (select10_law 1543 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  · exact remove_law _ _ _ _ _ (select1_law 1163 (by decide)) (select2_law 1163 (by decide)) (select4_law 1163 (by decide)) (select8_law 1163 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  · exact remove_law _ _ _ _ _ (select1_law 1673 (by decide)) (select4_law 1673 (by decide)) (select8_law 1673 (by decide)) (select10_law 1673 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  · exact remove_law _ _ _ _ _ (select1_law 1047 (by decide)) (select2_law 1047 (by decide)) (select3_law 1047 (by decide)) (select5_law 1047 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  · exact remove_law _ _ _ _ _ (select1_law 1095 (by decide)) (select2_law 1095 (by decide)) (select3_law 1095 (by decide)) (select7_law 1095 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  · exact remove_law _ _ _ _ _ (select1_law 1107 (by decide)) (select2_law 1107 (by decide)) (select5_law 1107 (by decide)) (select7_law 1107 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  · exact remove_law _ _ _ _ _ (select1_law 651 (by decide)) (select2_law 651 (by decide)) (select4_law 651 (by decide)) (select8_law 651 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  · exact remove_law _ _ _ _ _ (select1_law 1177 (by decide)) (select4_law 1177 (by decide)) (select5_law 1177 (by decide)) (select8_law 1177 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  · exact remove_law _ _ _ _ _ (select1_law 1233 (by decide)) (select5_law 1233 (by decide)) (select7_law 1233 (by decide)) (select8_law 1233 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  · exact remove_law _ _ _ _ _ (select1_law 1585 (by decide)) (select5_law 1585 (by decide)) (select6_law 1585 (by decide)) (select10_law 1585 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  · exact remove_law _ _ _ _ _ (select1_law 1633 (by decide)) (select6_law 1633 (by decide)) (select7_law 1633 (by decide)) (select10_law 1633 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  · exact remove_law _ _ _ _ _ (select2_law 1110 (by decide)) (select3_law 1110 (by decide)) (select5_law 1110 (by decide)) (select7_law 1110 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  · exact remove_law _ _ _ _ _ (select2_law 678 (by decide)) (select3_law 678 (by decide)) (select6_law 678 (by decide)) (select8_law 678 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  · exact remove_law _ _ _ _ _ (select2_law 1166 (by decide)) (select3_law 1166 (by decide)) (select4_law 1166 (by decide)) (select8_law 1166 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  · exact remove_law _ _ _ _ _ (select2_law 1354 (by decide)) (select4_law 1354 (by decide)) (select7_law 1354 (by decide)) (select9_law 1354 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  · exact remove_law _ _ _ _ _ (select1_law 151 (by decide)) (select2_law 151 (by decide)) (select3_law 151 (by decide)) (select5_law 151 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  · exact remove_law _ _ _ _ _ (select1_law 279 (by decide)) (select2_law 279 (by decide)) (select3_law 279 (by decide)) (select5_law 279 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  · exact remove_law _ _ _ _ _ (select1_law 535 (by decide)) (select2_law 535 (by decide)) (select3_law 535 (by decide)) (select5_law 535 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  · exact remove_law _ _ _ _ _ (select1_law 397 (by decide)) (select3_law 397 (by decide)) (select4_law 397 (by decide)) (select8_law 397 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  · exact remove_law _ _ _ _ _ (select1_law 781 (by decide)) (select3_law 781 (by decide)) (select4_law 781 (by decide)) (select9_law 781 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  · exact remove_law _ _ _ _ _ (select1_law 403 (by decide)) (select2_law 403 (by decide)) (select5_law 403 (by decide)) (select8_law 403 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  · exact remove_law _ _ _ _ _ (select1_law 787 (by decide)) (select2_law 787 (by decide)) (select5_law 787 (by decide)) (select9_law 787 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  · exact remove_law _ _ _ _ _ (select1_law 665 (by decide)) (select4_law 665 (by decide)) (select5_law 665 (by decide)) (select8_law 665 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  · exact remove_law _ _ _ _ _ (select2_law 406 (by decide)) (select3_law 406 (by decide)) (select5_law 406 (by decide)) (select8_law 406 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  · exact remove_law _ _ _ _ _ (select2_law 790 (by decide)) (select3_law 790 (by decide)) (select5_law 790 (by decide)) (select9_law 790 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  · exact remove_law _ _ _ _ _ (select2_law 714 (by decide)) (select4_law 714 (by decide)) (select7_law 714 (by decide)) (select8_law 714 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  · exact remove_law _ _ _ _ _ (select2_law 1178 (by decide)) (select4_law 1178 (by decide)) (select5_law 1178 (by decide)) (select8_law 1178 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  · exact remove_law _ _ _ _ _ (select2_law 1234 (by decide)) (select5_law 1234 (by decide)) (select7_law 1234 (by decide)) (select8_law 1234 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  · exact remove_law _ _ _ _ _ (select3_law 668 (by decide)) (select4_law 668 (by decide)) (select5_law 668 (by decide)) (select8_law 668 (by decide)) (by norm_num) (by norm_num) (by norm_num)

theorem hard_law (m : Nat) (hm : m∈privateRows) :
    m∈designs ∧ ¬ Wins m ∧ (∀ b, b∈privateRows → m≠b → Wins (m ||| b)) := by
  have z := List.all_eq_true.mp separation_law m hm
  simp only [Bool.and_eq_true,decide_eq_true_eq] at z
  obtain ⟨⟨⟨lo,f⟩,g⟩,h⟩ := z
  refine ⟨List.mem_filter.mpr ⟨(grid_law _).mpr lo,f⟩,veto_law m (below_law _ g),?_⟩
  intro b hb ne
  have p := List.all_eq_true.mp h b hb
  rcases Bool.or_eq_true_iff.mp p with k|k
  · exact (ne (beq_iff_eq.mp k)).elim
  exact above_law _ k

abbrev Path := Q × Q × Q

def Spoils (m : Nat) (r : Path) :=
  Allowed r.1 r.2.1 r.2.2 ∧ ¬Hyper r.1 r.2.1 r.2.2 ∧
  ((∃ v, RecordX 12 (cut (Pick m) v) r.1 r.2.2 ∧ RecordY 12 Survival.FourY r.2.1 r.2.2) ∨
   (∃ v, RecordX 12 (Pick m) r.1 r.2.2 ∧ RecordY 12 (cut Survival.FourY v) r.2.1 r.2.2))

theorem retained_law (m : Nat) (hm : m∈privateRows) (r : Path) (bad : Spoils m r) :
    RecordX 12 (Pick m) r.1 r.2.2 ∧ ∃ v, RecordY 12 (cut Survival.FourY v) r.2.1 r.2.2 := by
  obtain ⟨leg,no,⟨v,xs,ys⟩|⟨v,xs,ys⟩⟩ := bad
  · have t : EveryY Survival.FourY := by simp [EveryY,Survival.FourY]
    exact (no (enough_law 12 (by decide) _ _ (HardCases.triple_law m hm v) t _ _ _ leg xs ys)).elim
  exact ⟨xs,v,ys⟩

theorem distinct_law (m n : Nat) (hm : m∈privateRows) (hn : n∈privateRows)
    (r : Path) (left : Spoils m r) (right : Spoils n r) : m=n := by
  obtain ⟨a,u,b⟩ := retained_law m hm r left
  have c := (retained_law n hn r right).1
  by_contra ne
  have good := (hard_law m hm).2.2 n hn ne
  apply left.2.1
  apply good.2 u r.1 r.2.1 r.2.2 left.1 _ b
  intro w g
  rcases union_law m n w g.2 with i|j
  · exact a w ⟨g.1,i⟩
  exact c w ⟨g.1,j⟩
end HardCases
