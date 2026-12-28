import FourSigns
import ImageForm
import ConicClock
import WallTimes
import TimeBoxes
import ClockFaces
import FourY
noncomputable section
namespace ThreeX
open ClockAlgebra ClockRank Crossings FourSigns ImageForm ConicClock WallTimes TimeBoxes ClockFaces FourY
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192




def Seven (n : Nat) (p q d : Q) :=
  Agrees n originX p d 1 ∧ Agrees n originX p d 9 ∧ Agrees n originX p d 21 ∧
  Agrees n originY q d 9 ∧ Agrees n originY q d 11 ∧ Agrees n originY q d 13 ∧ Agrees n originY q d 15

theorem selection_law (n : Nat) (p q d : Q) (z : AllEvents n p q d) : Seven n p q d := by
  obtain ⟨i,j,_,k,s⟩ := z.1
  exact ⟨i,j,k,s⟩

theorem image_law (n : Nat) (g : 8≤n) (p q d : Q) (ok : Allowed p q d)
    (keep : Seven n p q d) : Hyper p q d := by
  obtain ⟨z0,z1,_,z3,z4,z5,z6,z7⟩ := guides_law
  obtain ⟨x0,x1,x3,x4,x5,x6,x7⟩ := keep
  have x : 0<qa d := by simpa [val] using ok.1 0 le_rfl (by norm_num)
  have y := ok.1 1 (by norm_num) le_rfl
  have h0 := (box_law _ g _ _ _ parent_law.2.1 ok.1 ok.2.1 _ _ _ _ _ z0 x0).2
  have h1 := (box_law _ g _ _ _ parent_law.2.1 ok.1 ok.2.1 _ _ _ _ _ z1 x1).1
  have h3 := (box_law _ g _ _ _ parent_law.2.1 ok.1 ok.2.1 _ _ _ _ _ z3 x3).2
  have a := box_law _ g _ _ _ parent_law.2.2 ok.1 ok.2.2 _ _ _ _ _ z4 x4
  have b := box_law _ g _ _ _ parent_law.2.2 ok.1 ok.2.2 _ _ _ _ _ z5 x5
  have c := box_law _ g _ _ _ parent_law.2.2 ok.1 ok.2.2 _ _ _ _ _ z6 x6
  have e := box_law _ g _ _ _ parent_law.2.2 ok.1 ok.2.2 _ _ _ _ _ z7 x7
  have initial := FourY.first_law q d x y a.1 b.2 c.1 e.2
  have inner := FourY.inside_law q d x y a.2 b.2 c.1 e.2
  have ending := FourY.last_law q d x y a.2 b.1 c.2 e.1
  have ar := positive_law d x (squeeze_law q d a.1 b.2 c.1 e.2)
  have v : volume p q d ≠ 0 := by
    apply FourY.separate_law p q d ok.2.1 (21083750/2000000000) (745691650/2000000000) (1831433470/2000000000)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · unfold probe swing at h0
      unfold strip at initial
      unfold chord
      linarith only [h0,initial]
    · unfold probe swing at h1
      unfold strip at inner
      unfold chord
      linarith only [h1,inner]
    · unfold probe swing at h3
      unfold strip at ending
      unfold chord
      linarith only [h3,ending]
  refine ⟨drawing_law _ _ _ ok.1 v,?_⟩
  rw [outline_law]
  exact mul_pos (mul_self_pos.mpr v) ar

theorem precision_law (n : Nat) : Forces n Seven ↔ 8≤n := by
  constructor
  · intro got
    by_contra! h
    exact lt_asymm (got _ _ _ rival_law (selection_law _ _ _ _ (alternative_law n h))).2 ellipse_law.2
  exact ThreeX.image_law n
end ThreeX
