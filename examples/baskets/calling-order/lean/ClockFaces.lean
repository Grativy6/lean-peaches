import FourSigns
import ImageForm
import ConicClock
import WallTimes
import TimeBoxes
noncomputable section
namespace ClockFaces
open ClockAlgebra ClockRank Crossings FourSigns ImageForm ConicClock WallTimes TimeBoxes
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192




def Selected (n : Nat) (p q d : Q) :=
  Agrees n originX p d 1 ∧
  Agrees n originX p d 9 ∧
  Agrees n originX p d 15 ∧
  Agrees n originX p d 21 ∧
  Agrees n originY q d 9 ∧
  Agrees n originY q d 11 ∧
  Agrees n originY q d 13 ∧
  Agrees n originY q d 15

def AllEvents (n : Nat) (p q d : Q) :=
  Selected n p q d ∧
  Agrees n originX p d 3 ∧
  Agrees n originX p d 5 ∧
  Agrees n originX p d 7 ∧
  Agrees n originX p d 11 ∧
  Agrees n originX p d 13 ∧
  Agrees n originX p d 17 ∧
  Agrees n originX p d 19



theorem guides_law :
  Guide originX 1 21083729 21083750 21083731 1054187 ∧
  Guide originX 9 745691650 745691670 745691667 37284583 ∧
  Guide originX 15 1288737930 1288737950 1288737939 64436897 ∧
  Guide originX 21 1831433450 1831433470 1831433464 91571673 ∧
  Guide originY 9 312700748 312700770 312700750 15635038 ∧
  Guide originY 11 755279169 755279190 755279171 37763959 ∧
  Guide originY 13 1197832730 1197832750 1197832743 59891637 ∧
  Guide originY 15 1640361350 1640361370 1640361366 82018068 := by
  norm_num [Guide,probe,swing,originX,originY,base,val,qa,qb,qc,mkQ,Crossings.cast]

theorem upper_law (n : Nat) (g : 8≤n) (p q d : Q) (ok : Allowed p q d)
    (rec : Selected n p q d) : Hyper p q d := by
  obtain ⟨z0,z1,z2,z3,z4,z5,z6,z7⟩ := guides_law
  obtain ⟨x0,x1,x2,x3,x4,x5,x6,x7⟩ := rec
  have init : 0<qa d := by simpa [val] using ok.1 0 le_rfl (by norm_num)
  have b0 := box_law n g _ _ _ parent_law.2.1 ok.1 ok.2.1 _ _ _ _ _ z0 x0
  have b1 := box_law n g _ _ _ parent_law.2.1 ok.1 ok.2.1 _ _ _ _ _ z1 x1
  have b2 := box_law n g _ _ _ parent_law.2.1 ok.1 ok.2.1 _ _ _ _ _ z2 x2
  have b3 := box_law n g _ _ _ parent_law.2.1 ok.1 ok.2.1 _ _ _ _ _ z3 x3
  have b4 := box_law n g _ _ _ parent_law.2.2 ok.1 ok.2.2 _ _ _ _ _ z4 x4
  have b5 := box_law n g _ _ _ parent_law.2.2 ok.1 ok.2.2 _ _ _ _ _ z5 x5
  have b6 := box_law n g _ _ _ parent_law.2.2 ok.1 ok.2.2 _ _ _ _ _ z6 x6
  have b7 := box_law n g _ _ _ parent_law.2.2 ok.1 ok.2.2 _ _ _ _ _ z7 x7
  apply fit_law p q d ok
  · exact FourSigns.left_law p q d init b0.2 b1.1 b2.2 b3.1 b4.1 b5.2 b6.1 b7.2
  · exact FourSigns.center_law p q d init b0.2 b1.1 b2.2 b3.1 b4.1 b5.2 b6.1 b7.2
  · exact FourSigns.right_law p q d init b0.2 b1.1 b2.2 b3.2 b4.1 b5.2 b6.1 b7.1
  · exact FourSigns.far_law p q d init b0.1 b1.2 b2.1 b3.2 b4.1 b5.2 b6.1 b7.2

theorem brackets_law :
  Brackets originX rivalX 1 105419 ∧
  Brackets originX rivalX 9 3728458 ∧
  Brackets originX rivalX 15 6443690 ∧
  Brackets originX rivalX 21 9157167 ∧
  Brackets originY rivalY 9 1563504 ∧
  Brackets originY rivalY 11 3776396 ∧
  Brackets originY rivalY 13 5989164 ∧
  Brackets originY rivalY 15 8201807 ∧
  Brackets originX rivalX 3 1011471 ∧
  Brackets originX rivalX 5 1917329 ∧
  Brackets originX rivalX 7 2822991 ∧
  Brackets originX rivalX 11 4633730 ∧
  Brackets originX rivalX 13 5538808 ∧
  Brackets originX rivalX 17 7348377 ∧
  Brackets originX rivalX 19 8252870 := by
  norm_num [Brackets,swing,originX,originY,base,rivalX,rivalY,rivalD,val,qa,qb,qc,mkQ,Crossings.cast]

theorem aligned_law (n : Nat) (h : n<8) :
  Nested n 105419 ∧
  Nested n 3728458 ∧
  Nested n 6443690 ∧
  Nested n 9157167 ∧
  Nested n 1563504 ∧
  Nested n 3776396 ∧
  Nested n 5989164 ∧
  Nested n 8201807 ∧
  Nested n 1011471 ∧
  Nested n 1917329 ∧
  Nested n 2822991 ∧
  Nested n 4633730 ∧
  Nested n 5538808 ∧
  Nested n 7348377 ∧
  Nested n 8252870 := by
  have hn : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 := by omega
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨1,by decide⟩,⟨1,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨1,by decide⟩,⟨1,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨1,by decide⟩,⟨1,by decide⟩,⟨1,by decide⟩⟩
  · exact ⟨⟨0,by decide⟩,⟨4,by decide⟩,⟨6,by decide⟩,⟨9,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨6,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩,⟨2,by decide⟩,⟨3,by decide⟩,⟨5,by decide⟩,⟨6,by decide⟩,⟨7,by decide⟩,⟨8,by decide⟩⟩
  · exact ⟨⟨1,by decide⟩,⟨37,by decide⟩,⟨64,by decide⟩,⟨92,by decide⟩,⟨16,by decide⟩,⟨38,by decide⟩,⟨60,by decide⟩,⟨82,by decide⟩,⟨10,by decide⟩,⟨19,by decide⟩,⟨28,by decide⟩,⟨46,by decide⟩,⟨55,by decide⟩,⟨73,by decide⟩,⟨83,by decide⟩⟩
  · exact ⟨⟨11,by decide⟩,⟨373,by decide⟩,⟨644,by decide⟩,⟨916,by decide⟩,⟨156,by decide⟩,⟨378,by decide⟩,⟨599,by decide⟩,⟨820,by decide⟩,⟨101,by decide⟩,⟨192,by decide⟩,⟨282,by decide⟩,⟨463,by decide⟩,⟨554,by decide⟩,⟨735,by decide⟩,⟨825,by decide⟩⟩
  · exact ⟨⟨105,by decide⟩,⟨3728,by decide⟩,⟨6444,by decide⟩,⟨9157,by decide⟩,⟨1564,by decide⟩,⟨3776,by decide⟩,⟨5989,by decide⟩,⟨8202,by decide⟩,⟨1011,by decide⟩,⟨1917,by decide⟩,⟨2823,by decide⟩,⟨4634,by decide⟩,⟨5539,by decide⟩,⟨7348,by decide⟩,⟨8253,by decide⟩⟩
  · exact ⟨⟨1054,by decide⟩,⟨37285,by decide⟩,⟨64437,by decide⟩,⟨91572,by decide⟩,⟨15635,by decide⟩,⟨37764,by decide⟩,⟨59892,by decide⟩,⟨82018,by decide⟩,⟨10115,by decide⟩,⟨19173,by decide⟩,⟨28230,by decide⟩,⟨46337,by decide⟩,⟨55388,by decide⟩,⟨73484,by decide⟩,⟨82529,by decide⟩⟩
  · exact ⟨⟨10542,by decide⟩,⟨372846,by decide⟩,⟨644369,by decide⟩,⟨915717,by decide⟩,⟨156350,by decide⟩,⟨377640,by decide⟩,⟨598916,by decide⟩,⟨820181,by decide⟩,⟨101147,by decide⟩,⟨191733,by decide⟩,⟨282299,by decide⟩,⟨463373,by decide⟩,⟨553881,by decide⟩,⟨734838,by decide⟩,⟨825287,by decide⟩⟩
  · exact ⟨⟨105419,by decide⟩,⟨3728458,by decide⟩,⟨6443690,by decide⟩,⟨9157167,by decide⟩,⟨1563504,by decide⟩,⟨3776396,by decide⟩,⟨5989164,by decide⟩,⟨8201807,by decide⟩,⟨1011471,by decide⟩,⟨1917329,by decide⟩,⟨2822991,by decide⟩,⟨4633730,by decide⟩,⟨5538808,by decide⟩,⟨7348377,by decide⟩,⟨8252870,by decide⟩⟩

theorem alternative_law (n : Nat) (h : n<8) : AllEvents n rivalX rivalY rivalD := by
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14⟩ := brackets_law
  obtain ⟨i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,i10,i11,i12,i13,i14⟩ := aligned_law n h
  exact ⟨⟨lower_law n _ _ _ _ i0 b0,lower_law n _ _ _ _ i1 b1,lower_law n _ _ _ _ i2 b2,lower_law n _ _ _ _ i3 b3,lower_law n _ _ _ _ i4 b4,lower_law n _ _ _ _ i5 b5,lower_law n _ _ _ _ i6 b6,lower_law n _ _ _ _ i7 b7⟩,lower_law n _ _ _ _ i8 b8,lower_law n _ _ _ _ i9 b9,lower_law n _ _ _ _ i10 b10,lower_law n _ _ _ _ i11 b11,lower_law n _ _ _ _ i12 b12,lower_law n _ _ _ _ i13 b13,lower_law n _ _ _ _ i14 b14⟩

theorem exists_law (n : Nat) (p : Q) (w : K)
    (low : swing 10 p base w 0 < 0) (high : 0 < swing 10 p base w 1) :
    Agrees n p p base w := by
  obtain ⟨a,hit,_⟩ := TimeBoxes.visit_law p base w 0 1 le_rfl (by norm_num) le_rfl low high
  let u := (10:K)^n*a+1/2
  have x := Int.floor_le u
  have y := Int.lt_floor_add_one u
  have z : Seen ⌊u⌋ (2*10^n*a) := by
    unfold Seen Crossings.cast
    dsimp [u] at *
    constructor <;> linarith
  exact ⟨a,a,hit,hit,⌊u⌋,z,z⟩

theorem complete_law (n : Nat) : AllEvents n originX originY base := by
  unfold AllEvents Selected
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals apply exists_law <;> norm_num [swing,originX,originY,base,val,mkQ,qa,qb,qc]

def Ends (p q d : Q) :=
  swing 10 p d (-1) 0>0 ∧ swing 10 p d 1 0<0 ∧
  swing 10 q d 7 0>0 ∧ swing 10 q d 9 0<0 ∧
  swing 10 p d 21 1>0 ∧ swing 10 p d 23 1<0 ∧
  swing 10 q d 15 1>0 ∧ swing 10 q d 17 1<0

theorem endpoints_law : Ends originX originY base ∧ Ends rivalX rivalY rivalD := by
  norm_num [Ends,swing,originX,originY,base,rivalX,rivalY,rivalD,val,mkQ,qa,qb,qc]

theorem reference_law : Hyper originX originY base := by
  exact upper_law 8 (by decide) _ _ _ parent_law (complete_law 8).1

def Forces (n : Nat) (record : Nat → Q → Q → Q → Prop) :=
  ∀ p q d : Q, Allowed p q d → record n p q d → Hyper p q d

theorem exact_law (n : Nat) (record : Nat → Q → Q → Q → Prop)
    (keeps : ∀ p q d, record n p q d → Selected n p q d)
    (within : ∀ p q d, AllEvents n p q d → record n p q d) :
    Forces n record ↔ 8 ≤ n := by
  constructor
  · intro s
    by_contra! g
    have k := (s _ _ _ rival_law (within _ _ _ (alternative_law n g))).2
    exact (lt_asymm k ellipse_law.2)
  · intro g p q d ok c
    exact upper_law n g p q d ok (keeps _ _ _ c)

theorem minimal_law (n : Nat) :
    (Forces n Selected ↔ 8≤n) ∧ (Forces n AllEvents ↔ 8≤n) :=
  ⟨exact_law _ _ (fun _ _ _ h => h) (fun _ _ _ h => h.1),
   exact_law _ _ (fun _ _ _ h => h.1) (fun _ _ _ h => h)⟩
end ClockFaces
