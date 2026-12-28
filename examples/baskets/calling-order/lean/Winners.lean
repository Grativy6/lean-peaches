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
import Extrapolate
import ExtrapolateII
import ExtrapolateIII
import ExtrapolateIV
noncomputable section
namespace Winners
open ClockAlgebra ClockRank Crossings ImageForm FourSigns ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable SwapY FourRivals TileChoice AllFour FineWindows OneAway Survival ExactCell FarSide Landmarks Layouts FieldTest Extrapolate ExtrapolateII ExtrapolateIII ExtrapolateIV
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192




theorem win1_law : Wins 1547 := by
  apply ready_law 1547 _ _ _ _ (select1_law 1547 (by decide)) (select2_law 1547 (by decide)) (select4_law 1547 (by decide)) (select10_law 1547 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b1 := read _ _ sourceX1_law (xs _ (select1_law 1547 (by decide)))
  have b2 := read _ _ sourceX2_law (xs _ (select2_law 1547 (by decide)))
  have b4 := read _ _ sourceX4_law (xs _ (select4_law 1547 (by decide)))
  have b10 := read _ _ sourceX10_law (xs _ (select10_law 1547 (by decide)))
  have b11 := read _ _ sourceX11_law (xs _ (select11_law 1547 (by decide)))
  have f := box1_law p d pos b1 b2 b4 b10 b11
  exact ⟨f,east2_law p d pos f b1 b2 b11⟩

theorem win2_law : Wins 659 := by
  apply ready_law 659 _ _ _ _ (select1_law 659 (by decide)) (select2_law 659 (by decide)) (select5_law 659 (by decide)) (select8_law 659 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b1 := read _ _ sourceX1_law (xs _ (select1_law 659 (by decide)))
  have b2 := read _ _ sourceX2_law (xs _ (select2_law 659 (by decide)))
  have b5 := read _ _ sourceX5_law (xs _ (select5_law 659 (by decide)))
  have b8 := read _ _ sourceX8_law (xs _ (select8_law 659 (by decide)))
  have b10 := read _ _ sourceX10_law (xs _ (select10_law 659 (by decide)))
  have f := box2_law p d pos b1 b2 b5 b8 b10
  exact ⟨f,east4_law p d pos f b1 b8 b10⟩

theorem win3_law : Wins 1171 := by
  apply ready_law 1171 _ _ _ _ (select1_law 1171 (by decide)) (select2_law 1171 (by decide)) (select5_law 1171 (by decide)) (select8_law 1171 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b1 := read _ _ sourceX1_law (xs _ (select1_law 1171 (by decide)))
  have b2 := read _ _ sourceX2_law (xs _ (select2_law 1171 (by decide)))
  have b5 := read _ _ sourceX5_law (xs _ (select5_law 1171 (by decide)))
  have b8 := read _ _ sourceX8_law (xs _ (select8_law 1171 (by decide)))
  have b11 := read _ _ sourceX11_law (xs _ (select11_law 1171 (by decide)))
  have f := box3_law p d pos b1 b2 b5 b8 b11
  exact ⟨f,east2_law p d pos f b1 b2 b11⟩

theorem win4_law : Wins 1299 := by
  apply ready_law 1299 _ _ _ _ (select1_law 1299 (by decide)) (select2_law 1299 (by decide)) (select5_law 1299 (by decide)) (select9_law 1299 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b1 := read _ _ sourceX1_law (xs _ (select1_law 1299 (by decide)))
  have b2 := read _ _ sourceX2_law (xs _ (select2_law 1299 (by decide)))
  have b5 := read _ _ sourceX5_law (xs _ (select5_law 1299 (by decide)))
  have b9 := read _ _ sourceX9_law (xs _ (select9_law 1299 (by decide)))
  have b11 := read _ _ sourceX11_law (xs _ (select11_law 1299 (by decide)))
  have f := box4_law p d pos b1 b2 b5 b9 b11
  exact ⟨f,east2_law p d pos f b1 b2 b11⟩

theorem win5_law : Wins 1555 := by
  apply ready_law 1555 _ _ _ _ (select1_law 1555 (by decide)) (select2_law 1555 (by decide)) (select5_law 1555 (by decide)) (select10_law 1555 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b1 := read _ _ sourceX1_law (xs _ (select1_law 1555 (by decide)))
  have b2 := read _ _ sourceX2_law (xs _ (select2_law 1555 (by decide)))
  have b5 := read _ _ sourceX5_law (xs _ (select5_law 1555 (by decide)))
  have b10 := read _ _ sourceX10_law (xs _ (select10_law 1555 (by decide)))
  have b11 := read _ _ sourceX11_law (xs _ (select11_law 1555 (by decide)))
  have f := box5_law p d pos b1 b2 b5 b10 b11
  exact ⟨f,east2_law p d pos f b1 b2 b11⟩

theorem win6_law : Wins 1187 := by
  apply ready_law 1187 _ _ _ _ (select1_law 1187 (by decide)) (select2_law 1187 (by decide)) (select6_law 1187 (by decide)) (select8_law 1187 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b1 := read _ _ sourceX1_law (xs _ (select1_law 1187 (by decide)))
  have b2 := read _ _ sourceX2_law (xs _ (select2_law 1187 (by decide)))
  have b6 := read _ _ sourceX6_law (xs _ (select6_law 1187 (by decide)))
  have b8 := read _ _ sourceX8_law (xs _ (select8_law 1187 (by decide)))
  have b11 := read _ _ sourceX11_law (xs _ (select11_law 1187 (by decide)))
  have f := box6_law p d pos b1 b2 b6 b8 b11
  exact ⟨f,east2_law p d pos f b1 b2 b11⟩

theorem win7_law : Wins 1315 := by
  apply ready_law 1315 _ _ _ _ (select1_law 1315 (by decide)) (select2_law 1315 (by decide)) (select6_law 1315 (by decide)) (select9_law 1315 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b1 := read _ _ sourceX1_law (xs _ (select1_law 1315 (by decide)))
  have b2 := read _ _ sourceX2_law (xs _ (select2_law 1315 (by decide)))
  have b6 := read _ _ sourceX6_law (xs _ (select6_law 1315 (by decide)))
  have b9 := read _ _ sourceX9_law (xs _ (select9_law 1315 (by decide)))
  have b11 := read _ _ sourceX11_law (xs _ (select11_law 1315 (by decide)))
  have f := box7_law p d pos b1 b2 b6 b9 b11
  exact ⟨f,east2_law p d pos f b1 b2 b11⟩

theorem win8_law : Wins 1571 := by
  apply ready_law 1571 _ _ _ _ (select1_law 1571 (by decide)) (select2_law 1571 (by decide)) (select6_law 1571 (by decide)) (select10_law 1571 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b1 := read _ _ sourceX1_law (xs _ (select1_law 1571 (by decide)))
  have b2 := read _ _ sourceX2_law (xs _ (select2_law 1571 (by decide)))
  have b6 := read _ _ sourceX6_law (xs _ (select6_law 1571 (by decide)))
  have b10 := read _ _ sourceX10_law (xs _ (select10_law 1571 (by decide)))
  have b11 := read _ _ sourceX11_law (xs _ (select11_law 1571 (by decide)))
  have f := box8_law p d pos b1 b2 b6 b10 b11
  exact ⟨f,east2_law p d pos f b1 b2 b11⟩

theorem win9_law : Wins 707 := by
  apply ready_law 707 _ _ _ _ (select1_law 707 (by decide)) (select2_law 707 (by decide)) (select7_law 707 (by decide)) (select8_law 707 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b1 := read _ _ sourceX1_law (xs _ (select1_law 707 (by decide)))
  have b2 := read _ _ sourceX2_law (xs _ (select2_law 707 (by decide)))
  have b7 := read _ _ sourceX7_law (xs _ (select7_law 707 (by decide)))
  have b8 := read _ _ sourceX8_law (xs _ (select8_law 707 (by decide)))
  have b10 := read _ _ sourceX10_law (xs _ (select10_law 707 (by decide)))
  have f := box9_law p d pos b1 b2 b7 b8 b10
  exact ⟨f,east4_law p d pos f b1 b8 b10⟩

theorem win10_law : Wins 1219 := by
  apply ready_law 1219 _ _ _ _ (select1_law 1219 (by decide)) (select2_law 1219 (by decide)) (select7_law 1219 (by decide)) (select8_law 1219 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b1 := read _ _ sourceX1_law (xs _ (select1_law 1219 (by decide)))
  have b2 := read _ _ sourceX2_law (xs _ (select2_law 1219 (by decide)))
  have b7 := read _ _ sourceX7_law (xs _ (select7_law 1219 (by decide)))
  have b8 := read _ _ sourceX8_law (xs _ (select8_law 1219 (by decide)))
  have b11 := read _ _ sourceX11_law (xs _ (select11_law 1219 (by decide)))
  have f := box10_law p d pos b1 b2 b7 b8 b11
  exact ⟨f,east2_law p d pos f b1 b2 b11⟩

theorem win11_law : Wins 1347 := by
  apply ready_law 1347 _ _ _ _ (select1_law 1347 (by decide)) (select2_law 1347 (by decide)) (select7_law 1347 (by decide)) (select9_law 1347 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b1 := read _ _ sourceX1_law (xs _ (select1_law 1347 (by decide)))
  have b2 := read _ _ sourceX2_law (xs _ (select2_law 1347 (by decide)))
  have b7 := read _ _ sourceX7_law (xs _ (select7_law 1347 (by decide)))
  have b9 := read _ _ sourceX9_law (xs _ (select9_law 1347 (by decide)))
  have b11 := read _ _ sourceX11_law (xs _ (select11_law 1347 (by decide)))
  have f := box11_law p d pos b1 b2 b7 b9 b11
  exact ⟨f,east2_law p d pos f b1 b2 b11⟩

theorem win12_law : Wins 1603 := by
  apply ready_law 1603 _ _ _ _ (select1_law 1603 (by decide)) (select2_law 1603 (by decide)) (select7_law 1603 (by decide)) (select10_law 1603 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b1 := read _ _ sourceX1_law (xs _ (select1_law 1603 (by decide)))
  have b2 := read _ _ sourceX2_law (xs _ (select2_law 1603 (by decide)))
  have b7 := read _ _ sourceX7_law (xs _ (select7_law 1603 (by decide)))
  have b10 := read _ _ sourceX10_law (xs _ (select10_law 1603 (by decide)))
  have b11 := read _ _ sourceX11_law (xs _ (select11_law 1603 (by decide)))
  have f := box12_law p d pos b1 b2 b7 b10 b11
  exact ⟨f,east2_law p d pos f b1 b2 b11⟩

theorem win13_law : Wins 1667 := by
  apply ready_law 1667 _ _ _ _ (select1_law 1667 (by decide)) (select2_law 1667 (by decide)) (select8_law 1667 (by decide)) (select10_law 1667 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b1 := read _ _ sourceX1_law (xs _ (select1_law 1667 (by decide)))
  have b2 := read _ _ sourceX2_law (xs _ (select2_law 1667 (by decide)))
  have b8 := read _ _ sourceX8_law (xs _ (select8_law 1667 (by decide)))
  have b10 := read _ _ sourceX10_law (xs _ (select10_law 1667 (by decide)))
  have b11 := read _ _ sourceX11_law (xs _ (select11_law 1667 (by decide)))
  have f := box13_law p d pos b1 b2 b8 b10 b11
  exact ⟨f,east2_law p d pos f b1 b2 b11⟩

theorem win14_law : Wins 653 := by
  apply ready_law 653 _ _ _ _ (select1_law 653 (by decide)) (select3_law 653 (by decide)) (select4_law 653 (by decide)) (select8_law 653 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b1 := read _ _ sourceX1_law (xs _ (select1_law 653 (by decide)))
  have b3 := read _ _ sourceX3_law (xs _ (select3_law 653 (by decide)))
  have b4 := read _ _ sourceX4_law (xs _ (select4_law 653 (by decide)))
  have b8 := read _ _ sourceX8_law (xs _ (select8_law 653 (by decide)))
  have b10 := read _ _ sourceX10_law (xs _ (select10_law 653 (by decide)))
  have f := box14_law p d pos b1 b3 b4 b8 b10
  exact ⟨f,east4_law p d pos f b1 b8 b10⟩

theorem win15_law : Wins 1165 := by
  apply ready_law 1165 _ _ _ _ (select1_law 1165 (by decide)) (select3_law 1165 (by decide)) (select4_law 1165 (by decide)) (select8_law 1165 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b1 := read _ _ sourceX1_law (xs _ (select1_law 1165 (by decide)))
  have b3 := read _ _ sourceX3_law (xs _ (select3_law 1165 (by decide)))
  have b4 := read _ _ sourceX4_law (xs _ (select4_law 1165 (by decide)))
  have b8 := read _ _ sourceX8_law (xs _ (select8_law 1165 (by decide)))
  have b11 := read _ _ sourceX11_law (xs _ (select11_law 1165 (by decide)))
  have f := box15_law p d pos b1 b3 b4 b8 b11
  exact ⟨f,east1_law p d pos f b1 b3 b11⟩

theorem win16_law : Wins 1293 := by
  apply ready_law 1293 _ _ _ _ (select1_law 1293 (by decide)) (select3_law 1293 (by decide)) (select4_law 1293 (by decide)) (select9_law 1293 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b1 := read _ _ sourceX1_law (xs _ (select1_law 1293 (by decide)))
  have b3 := read _ _ sourceX3_law (xs _ (select3_law 1293 (by decide)))
  have b4 := read _ _ sourceX4_law (xs _ (select4_law 1293 (by decide)))
  have b9 := read _ _ sourceX9_law (xs _ (select9_law 1293 (by decide)))
  have b11 := read _ _ sourceX11_law (xs _ (select11_law 1293 (by decide)))
  have f := box16_law p d pos b1 b3 b4 b9 b11
  exact ⟨f,east1_law p d pos f b1 b3 b11⟩

theorem win17_law : Wins 1549 := by
  apply ready_law 1549 _ _ _ _ (select1_law 1549 (by decide)) (select3_law 1549 (by decide)) (select4_law 1549 (by decide)) (select10_law 1549 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b1 := read _ _ sourceX1_law (xs _ (select1_law 1549 (by decide)))
  have b3 := read _ _ sourceX3_law (xs _ (select3_law 1549 (by decide)))
  have b4 := read _ _ sourceX4_law (xs _ (select4_law 1549 (by decide)))
  have b10 := read _ _ sourceX10_law (xs _ (select10_law 1549 (by decide)))
  have b11 := read _ _ sourceX11_law (xs _ (select11_law 1549 (by decide)))
  have f := box17_law p d pos b1 b3 b4 b10 b11
  exact ⟨f,east1_law p d pos f b1 b3 b11⟩

theorem win18_law : Wins 1109 := by
  apply ready_law 1109 _ _ _ _ (select1_law 1109 (by decide)) (select3_law 1109 (by decide)) (select5_law 1109 (by decide)) (select7_law 1109 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b1 := read _ _ sourceX1_law (xs _ (select1_law 1109 (by decide)))
  have b3 := read _ _ sourceX3_law (xs _ (select3_law 1109 (by decide)))
  have b5 := read _ _ sourceX5_law (xs _ (select5_law 1109 (by decide)))
  have b7 := read _ _ sourceX7_law (xs _ (select7_law 1109 (by decide)))
  have b11 := read _ _ sourceX11_law (xs _ (select11_law 1109 (by decide)))
  have f := box18_law p d pos b1 b3 b5 b7 b11
  exact ⟨f,east1_law p d pos f b1 b3 b11⟩

theorem win19_law : Wins 405 := by
  apply ready_law 405 _ _ _ _ (select1_law 405 (by decide)) (select3_law 405 (by decide)) (select5_law 405 (by decide)) (select8_law 405 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b1 := read _ _ sourceX1_law (xs _ (select1_law 405 (by decide)))
  have b3 := read _ _ sourceX3_law (xs _ (select3_law 405 (by decide)))
  have b5 := read _ _ sourceX5_law (xs _ (select5_law 405 (by decide)))
  have b8 := read _ _ sourceX8_law (xs _ (select8_law 405 (by decide)))
  have b9 := read _ _ sourceX9_law (xs _ (select9_law 405 (by decide)))
  have f := box19_law p d pos b1 b3 b5 b8 b9
  exact ⟨f,east6_law p d pos f b1 b3 b5⟩

theorem win20_law : Wins 661 := by
  apply ready_law 661 _ _ _ _ (select1_law 661 (by decide)) (select3_law 661 (by decide)) (select5_law 661 (by decide)) (select8_law 661 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b1 := read _ _ sourceX1_law (xs _ (select1_law 661 (by decide)))
  have b3 := read _ _ sourceX3_law (xs _ (select3_law 661 (by decide)))
  have b5 := read _ _ sourceX5_law (xs _ (select5_law 661 (by decide)))
  have b8 := read _ _ sourceX8_law (xs _ (select8_law 661 (by decide)))
  have b10 := read _ _ sourceX10_law (xs _ (select10_law 661 (by decide)))
  have f := box20_law p d pos b1 b3 b5 b8 b10
  exact ⟨f,east4_law p d pos f b1 b8 b10⟩

theorem win21_law : Wins 1173 := by
  apply ready_law 1173 _ _ _ _ (select1_law 1173 (by decide)) (select3_law 1173 (by decide)) (select5_law 1173 (by decide)) (select8_law 1173 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b1 := read _ _ sourceX1_law (xs _ (select1_law 1173 (by decide)))
  have b3 := read _ _ sourceX3_law (xs _ (select3_law 1173 (by decide)))
  have b5 := read _ _ sourceX5_law (xs _ (select5_law 1173 (by decide)))
  have b8 := read _ _ sourceX8_law (xs _ (select8_law 1173 (by decide)))
  have b11 := read _ _ sourceX11_law (xs _ (select11_law 1173 (by decide)))
  have f := box21_law p d pos b1 b3 b5 b8 b11
  exact ⟨f,east1_law p d pos f b1 b3 b11⟩

theorem win22_law : Wins 789 := by
  apply ready_law 789 _ _ _ _ (select1_law 789 (by decide)) (select3_law 789 (by decide)) (select5_law 789 (by decide)) (select9_law 789 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b1 := read _ _ sourceX1_law (xs _ (select1_law 789 (by decide)))
  have b3 := read _ _ sourceX3_law (xs _ (select3_law 789 (by decide)))
  have b5 := read _ _ sourceX5_law (xs _ (select5_law 789 (by decide)))
  have b9 := read _ _ sourceX9_law (xs _ (select9_law 789 (by decide)))
  have b10 := read _ _ sourceX10_law (xs _ (select10_law 789 (by decide)))
  have f := box22_law p d pos b1 b3 b5 b9 b10
  exact ⟨f,east6_law p d pos f b1 b3 b5⟩

theorem win23_law : Wins 1301 := by
  apply ready_law 1301 _ _ _ _ (select1_law 1301 (by decide)) (select3_law 1301 (by decide)) (select5_law 1301 (by decide)) (select9_law 1301 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b1 := read _ _ sourceX1_law (xs _ (select1_law 1301 (by decide)))
  have b3 := read _ _ sourceX3_law (xs _ (select3_law 1301 (by decide)))
  have b5 := read _ _ sourceX5_law (xs _ (select5_law 1301 (by decide)))
  have b9 := read _ _ sourceX9_law (xs _ (select9_law 1301 (by decide)))
  have b11 := read _ _ sourceX11_law (xs _ (select11_law 1301 (by decide)))
  have f := box23_law p d pos b1 b3 b5 b9 b11
  exact ⟨f,east1_law p d pos f b1 b3 b11⟩

theorem win24_law : Wins 1557 := by
  apply ready_law 1557 _ _ _ _ (select1_law 1557 (by decide)) (select3_law 1557 (by decide)) (select5_law 1557 (by decide)) (select10_law 1557 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b1 := read _ _ sourceX1_law (xs _ (select1_law 1557 (by decide)))
  have b3 := read _ _ sourceX3_law (xs _ (select3_law 1557 (by decide)))
  have b5 := read _ _ sourceX5_law (xs _ (select5_law 1557 (by decide)))
  have b10 := read _ _ sourceX10_law (xs _ (select10_law 1557 (by decide)))
  have b11 := read _ _ sourceX11_law (xs _ (select11_law 1557 (by decide)))
  have f := box24_law p d pos b1 b3 b5 b10 b11
  exact ⟨f,east1_law p d pos f b1 b3 b11⟩

theorem win25_law : Wins 677 := by
  apply ready_law 677 _ _ _ _ (select1_law 677 (by decide)) (select3_law 677 (by decide)) (select6_law 677 (by decide)) (select8_law 677 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b1 := read _ _ sourceX1_law (xs _ (select1_law 677 (by decide)))
  have b3 := read _ _ sourceX3_law (xs _ (select3_law 677 (by decide)))
  have b6 := read _ _ sourceX6_law (xs _ (select6_law 677 (by decide)))
  have b8 := read _ _ sourceX8_law (xs _ (select8_law 677 (by decide)))
  have b10 := read _ _ sourceX10_law (xs _ (select10_law 677 (by decide)))
  have f := box25_law p d pos b1 b3 b6 b8 b10
  exact ⟨f,east4_law p d pos f b1 b8 b10⟩

theorem win26_law : Wins 1189 := by
  apply ready_law 1189 _ _ _ _ (select1_law 1189 (by decide)) (select3_law 1189 (by decide)) (select6_law 1189 (by decide)) (select8_law 1189 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b1 := read _ _ sourceX1_law (xs _ (select1_law 1189 (by decide)))
  have b3 := read _ _ sourceX3_law (xs _ (select3_law 1189 (by decide)))
  have b6 := read _ _ sourceX6_law (xs _ (select6_law 1189 (by decide)))
  have b8 := read _ _ sourceX8_law (xs _ (select8_law 1189 (by decide)))
  have b11 := read _ _ sourceX11_law (xs _ (select11_law 1189 (by decide)))
  have f := box26_law p d pos b1 b3 b6 b8 b11
  exact ⟨f,east1_law p d pos f b1 b3 b11⟩

theorem win27_law : Wins 1317 := by
  apply ready_law 1317 _ _ _ _ (select1_law 1317 (by decide)) (select3_law 1317 (by decide)) (select6_law 1317 (by decide)) (select9_law 1317 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b1 := read _ _ sourceX1_law (xs _ (select1_law 1317 (by decide)))
  have b3 := read _ _ sourceX3_law (xs _ (select3_law 1317 (by decide)))
  have b6 := read _ _ sourceX6_law (xs _ (select6_law 1317 (by decide)))
  have b9 := read _ _ sourceX9_law (xs _ (select9_law 1317 (by decide)))
  have b11 := read _ _ sourceX11_law (xs _ (select11_law 1317 (by decide)))
  have f := box27_law p d pos b1 b3 b6 b9 b11
  exact ⟨f,east1_law p d pos f b1 b3 b11⟩

theorem win28_law : Wins 1573 := by
  apply ready_law 1573 _ _ _ _ (select1_law 1573 (by decide)) (select3_law 1573 (by decide)) (select6_law 1573 (by decide)) (select10_law 1573 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b1 := read _ _ sourceX1_law (xs _ (select1_law 1573 (by decide)))
  have b3 := read _ _ sourceX3_law (xs _ (select3_law 1573 (by decide)))
  have b6 := read _ _ sourceX6_law (xs _ (select6_law 1573 (by decide)))
  have b10 := read _ _ sourceX10_law (xs _ (select10_law 1573 (by decide)))
  have b11 := read _ _ sourceX11_law (xs _ (select11_law 1573 (by decide)))
  have f := box28_law p d pos b1 b3 b6 b10 b11
  exact ⟨f,east1_law p d pos f b1 b3 b11⟩

theorem win29_law : Wins 709 := by
  apply ready_law 709 _ _ _ _ (select1_law 709 (by decide)) (select3_law 709 (by decide)) (select7_law 709 (by decide)) (select8_law 709 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b1 := read _ _ sourceX1_law (xs _ (select1_law 709 (by decide)))
  have b3 := read _ _ sourceX3_law (xs _ (select3_law 709 (by decide)))
  have b7 := read _ _ sourceX7_law (xs _ (select7_law 709 (by decide)))
  have b8 := read _ _ sourceX8_law (xs _ (select8_law 709 (by decide)))
  have b10 := read _ _ sourceX10_law (xs _ (select10_law 709 (by decide)))
  have f := box29_law p d pos b1 b3 b7 b8 b10
  exact ⟨f,east4_law p d pos f b1 b8 b10⟩

theorem win30_law : Wins 1221 := by
  apply ready_law 1221 _ _ _ _ (select1_law 1221 (by decide)) (select3_law 1221 (by decide)) (select7_law 1221 (by decide)) (select8_law 1221 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b1 := read _ _ sourceX1_law (xs _ (select1_law 1221 (by decide)))
  have b3 := read _ _ sourceX3_law (xs _ (select3_law 1221 (by decide)))
  have b7 := read _ _ sourceX7_law (xs _ (select7_law 1221 (by decide)))
  have b8 := read _ _ sourceX8_law (xs _ (select8_law 1221 (by decide)))
  have b11 := read _ _ sourceX11_law (xs _ (select11_law 1221 (by decide)))
  have f := box30_law p d pos b1 b3 b7 b8 b11
  exact ⟨f,east1_law p d pos f b1 b3 b11⟩

theorem win31_law : Wins 1349 := by
  apply ready_law 1349 _ _ _ _ (select1_law 1349 (by decide)) (select3_law 1349 (by decide)) (select7_law 1349 (by decide)) (select9_law 1349 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b1 := read _ _ sourceX1_law (xs _ (select1_law 1349 (by decide)))
  have b3 := read _ _ sourceX3_law (xs _ (select3_law 1349 (by decide)))
  have b7 := read _ _ sourceX7_law (xs _ (select7_law 1349 (by decide)))
  have b9 := read _ _ sourceX9_law (xs _ (select9_law 1349 (by decide)))
  have b11 := read _ _ sourceX11_law (xs _ (select11_law 1349 (by decide)))
  have f := box31_law p d pos b1 b3 b7 b9 b11
  exact ⟨f,east1_law p d pos f b1 b3 b11⟩

theorem win32_law : Wins 1605 := by
  apply ready_law 1605 _ _ _ _ (select1_law 1605 (by decide)) (select3_law 1605 (by decide)) (select7_law 1605 (by decide)) (select10_law 1605 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b1 := read _ _ sourceX1_law (xs _ (select1_law 1605 (by decide)))
  have b3 := read _ _ sourceX3_law (xs _ (select3_law 1605 (by decide)))
  have b7 := read _ _ sourceX7_law (xs _ (select7_law 1605 (by decide)))
  have b10 := read _ _ sourceX10_law (xs _ (select10_law 1605 (by decide)))
  have b11 := read _ _ sourceX11_law (xs _ (select11_law 1605 (by decide)))
  have f := box32_law p d pos b1 b3 b7 b10 b11
  exact ⟨f,east1_law p d pos f b1 b3 b11⟩

theorem win33_law : Wins 1669 := by
  apply ready_law 1669 _ _ _ _ (select1_law 1669 (by decide)) (select3_law 1669 (by decide)) (select8_law 1669 (by decide)) (select10_law 1669 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b1 := read _ _ sourceX1_law (xs _ (select1_law 1669 (by decide)))
  have b3 := read _ _ sourceX3_law (xs _ (select3_law 1669 (by decide)))
  have b8 := read _ _ sourceX8_law (xs _ (select8_law 1669 (by decide)))
  have b10 := read _ _ sourceX10_law (xs _ (select10_law 1669 (by decide)))
  have b11 := read _ _ sourceX11_law (xs _ (select11_law 1669 (by decide)))
  have f := box33_law p d pos b1 b3 b8 b10 b11
  exact ⟨f,east1_law p d pos f b1 b3 b11⟩

theorem win34_law : Wins 1561 := by
  apply ready_law 1561 _ _ _ _ (select1_law 1561 (by decide)) (select4_law 1561 (by decide)) (select5_law 1561 (by decide)) (select10_law 1561 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b1 := read _ _ sourceX1_law (xs _ (select1_law 1561 (by decide)))
  have b4 := read _ _ sourceX4_law (xs _ (select4_law 1561 (by decide)))
  have b5 := read _ _ sourceX5_law (xs _ (select5_law 1561 (by decide)))
  have b10 := read _ _ sourceX10_law (xs _ (select10_law 1561 (by decide)))
  have b11 := read _ _ sourceX11_law (xs _ (select11_law 1561 (by decide)))
  have f := box34_law p d pos b1 b4 b5 b10 b11
  exact ⟨f,east5_law p d pos f b1 b4 b11⟩

theorem win35_law : Wins 1577 := by
  apply ready_law 1577 _ _ _ _ (select1_law 1577 (by decide)) (select4_law 1577 (by decide)) (select6_law 1577 (by decide)) (select10_law 1577 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b1 := read _ _ sourceX1_law (xs _ (select1_law 1577 (by decide)))
  have b4 := read _ _ sourceX4_law (xs _ (select4_law 1577 (by decide)))
  have b6 := read _ _ sourceX6_law (xs _ (select6_law 1577 (by decide)))
  have b10 := read _ _ sourceX10_law (xs _ (select10_law 1577 (by decide)))
  have b11 := read _ _ sourceX11_law (xs _ (select11_law 1577 (by decide)))
  have f := box35_law p d pos b1 b4 b6 b10 b11
  exact ⟨f,east5_law p d pos f b1 b4 b11⟩

theorem win36_law : Wins 1225 := by
  apply ready_law 1225 _ _ _ _ (select1_law 1225 (by decide)) (select4_law 1225 (by decide)) (select7_law 1225 (by decide)) (select8_law 1225 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b1 := read _ _ sourceX1_law (xs _ (select1_law 1225 (by decide)))
  have b4 := read _ _ sourceX4_law (xs _ (select4_law 1225 (by decide)))
  have b7 := read _ _ sourceX7_law (xs _ (select7_law 1225 (by decide)))
  have b8 := read _ _ sourceX8_law (xs _ (select8_law 1225 (by decide)))
  have b11 := read _ _ sourceX11_law (xs _ (select11_law 1225 (by decide)))
  have f := box36_law p d pos b1 b4 b7 b8 b11
  exact ⟨f,east5_law p d pos f b1 b4 b11⟩

theorem win37_law : Wins 1353 := by
  apply ready_law 1353 _ _ _ _ (select1_law 1353 (by decide)) (select4_law 1353 (by decide)) (select7_law 1353 (by decide)) (select9_law 1353 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b1 := read _ _ sourceX1_law (xs _ (select1_law 1353 (by decide)))
  have b4 := read _ _ sourceX4_law (xs _ (select4_law 1353 (by decide)))
  have b7 := read _ _ sourceX7_law (xs _ (select7_law 1353 (by decide)))
  have b9 := read _ _ sourceX9_law (xs _ (select9_law 1353 (by decide)))
  have b11 := read _ _ sourceX11_law (xs _ (select11_law 1353 (by decide)))
  have f := box37_law p d pos b1 b4 b7 b9 b11
  exact ⟨f,east5_law p d pos f b1 b4 b11⟩

theorem win38_law : Wins 1609 := by
  apply ready_law 1609 _ _ _ _ (select1_law 1609 (by decide)) (select4_law 1609 (by decide)) (select7_law 1609 (by decide)) (select10_law 1609 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b1 := read _ _ sourceX1_law (xs _ (select1_law 1609 (by decide)))
  have b4 := read _ _ sourceX4_law (xs _ (select4_law 1609 (by decide)))
  have b7 := read _ _ sourceX7_law (xs _ (select7_law 1609 (by decide)))
  have b10 := read _ _ sourceX10_law (xs _ (select10_law 1609 (by decide)))
  have b11 := read _ _ sourceX11_law (xs _ (select11_law 1609 (by decide)))
  have f := box38_law p d pos b1 b4 b7 b10 b11
  exact ⟨f,east5_law p d pos f b1 b4 b11⟩

theorem win39_law : Wins 1617 := by
  apply ready_law 1617 _ _ _ _ (select1_law 1617 (by decide)) (select5_law 1617 (by decide)) (select7_law 1617 (by decide)) (select10_law 1617 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b1 := read _ _ sourceX1_law (xs _ (select1_law 1617 (by decide)))
  have b5 := read _ _ sourceX5_law (xs _ (select5_law 1617 (by decide)))
  have b7 := read _ _ sourceX7_law (xs _ (select7_law 1617 (by decide)))
  have b10 := read _ _ sourceX10_law (xs _ (select10_law 1617 (by decide)))
  have b11 := read _ _ sourceX11_law (xs _ (select11_law 1617 (by decide)))
  have f := box39_law p d pos b1 b5 b7 b10 b11
  exact ⟨f,east9_law p d pos f b1 b5 b7⟩

theorem win40_law : Wins 662 := by
  apply ready_law 662 _ _ _ _ (select2_law 662 (by decide)) (select3_law 662 (by decide)) (select5_law 662 (by decide)) (select8_law 662 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b2 := read _ _ sourceX2_law (xs _ (select2_law 662 (by decide)))
  have b3 := read _ _ sourceX3_law (xs _ (select3_law 662 (by decide)))
  have b5 := read _ _ sourceX5_law (xs _ (select5_law 662 (by decide)))
  have b8 := read _ _ sourceX8_law (xs _ (select8_law 662 (by decide)))
  have b10 := read _ _ sourceX10_law (xs _ (select10_law 662 (by decide)))
  have f := box40_law p d pos b2 b3 b5 b8 b10
  exact ⟨f,east7_law p d pos f b2 b3 b8⟩

theorem win41_law : Wins 1174 := by
  apply ready_law 1174 _ _ _ _ (select2_law 1174 (by decide)) (select3_law 1174 (by decide)) (select5_law 1174 (by decide)) (select8_law 1174 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b2 := read _ _ sourceX2_law (xs _ (select2_law 1174 (by decide)))
  have b3 := read _ _ sourceX3_law (xs _ (select3_law 1174 (by decide)))
  have b5 := read _ _ sourceX5_law (xs _ (select5_law 1174 (by decide)))
  have b8 := read _ _ sourceX8_law (xs _ (select8_law 1174 (by decide)))
  have b11 := read _ _ sourceX11_law (xs _ (select11_law 1174 (by decide)))
  have f := box41_law p d pos b2 b3 b5 b8 b11
  exact ⟨f,east3_law p d pos f b2 b3 b11⟩

theorem win42_law : Wins 1302 := by
  apply ready_law 1302 _ _ _ _ (select2_law 1302 (by decide)) (select3_law 1302 (by decide)) (select5_law 1302 (by decide)) (select9_law 1302 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b2 := read _ _ sourceX2_law (xs _ (select2_law 1302 (by decide)))
  have b3 := read _ _ sourceX3_law (xs _ (select3_law 1302 (by decide)))
  have b5 := read _ _ sourceX5_law (xs _ (select5_law 1302 (by decide)))
  have b9 := read _ _ sourceX9_law (xs _ (select9_law 1302 (by decide)))
  have b11 := read _ _ sourceX11_law (xs _ (select11_law 1302 (by decide)))
  have f := box42_law p d pos b2 b3 b5 b9 b11
  exact ⟨f,east3_law p d pos f b2 b3 b11⟩

theorem win43_law : Wins 1558 := by
  apply ready_law 1558 _ _ _ _ (select2_law 1558 (by decide)) (select3_law 1558 (by decide)) (select5_law 1558 (by decide)) (select10_law 1558 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b2 := read _ _ sourceX2_law (xs _ (select2_law 1558 (by decide)))
  have b3 := read _ _ sourceX3_law (xs _ (select3_law 1558 (by decide)))
  have b5 := read _ _ sourceX5_law (xs _ (select5_law 1558 (by decide)))
  have b10 := read _ _ sourceX10_law (xs _ (select10_law 1558 (by decide)))
  have b11 := read _ _ sourceX11_law (xs _ (select11_law 1558 (by decide)))
  have f := box43_law p d pos b2 b3 b5 b10 b11
  exact ⟨f,east3_law p d pos f b2 b3 b11⟩

theorem win44_law : Wins 1190 := by
  apply ready_law 1190 _ _ _ _ (select2_law 1190 (by decide)) (select3_law 1190 (by decide)) (select6_law 1190 (by decide)) (select8_law 1190 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b2 := read _ _ sourceX2_law (xs _ (select2_law 1190 (by decide)))
  have b3 := read _ _ sourceX3_law (xs _ (select3_law 1190 (by decide)))
  have b6 := read _ _ sourceX6_law (xs _ (select6_law 1190 (by decide)))
  have b8 := read _ _ sourceX8_law (xs _ (select8_law 1190 (by decide)))
  have b11 := read _ _ sourceX11_law (xs _ (select11_law 1190 (by decide)))
  have f := box44_law p d pos b2 b3 b6 b8 b11
  exact ⟨f,east3_law p d pos f b2 b3 b11⟩

theorem win45_law : Wins 1318 := by
  apply ready_law 1318 _ _ _ _ (select2_law 1318 (by decide)) (select3_law 1318 (by decide)) (select6_law 1318 (by decide)) (select9_law 1318 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b2 := read _ _ sourceX2_law (xs _ (select2_law 1318 (by decide)))
  have b3 := read _ _ sourceX3_law (xs _ (select3_law 1318 (by decide)))
  have b6 := read _ _ sourceX6_law (xs _ (select6_law 1318 (by decide)))
  have b9 := read _ _ sourceX9_law (xs _ (select9_law 1318 (by decide)))
  have b11 := read _ _ sourceX11_law (xs _ (select11_law 1318 (by decide)))
  have f := box45_law p d pos b2 b3 b6 b9 b11
  exact ⟨f,east3_law p d pos f b2 b3 b11⟩

theorem win46_law : Wins 1574 := by
  apply ready_law 1574 _ _ _ _ (select2_law 1574 (by decide)) (select3_law 1574 (by decide)) (select6_law 1574 (by decide)) (select10_law 1574 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b2 := read _ _ sourceX2_law (xs _ (select2_law 1574 (by decide)))
  have b3 := read _ _ sourceX3_law (xs _ (select3_law 1574 (by decide)))
  have b6 := read _ _ sourceX6_law (xs _ (select6_law 1574 (by decide)))
  have b10 := read _ _ sourceX10_law (xs _ (select10_law 1574 (by decide)))
  have b11 := read _ _ sourceX11_law (xs _ (select11_law 1574 (by decide)))
  have f := box46_law p d pos b2 b3 b6 b10 b11
  exact ⟨f,east3_law p d pos f b2 b3 b11⟩

theorem win47_law : Wins 710 := by
  apply ready_law 710 _ _ _ _ (select2_law 710 (by decide)) (select3_law 710 (by decide)) (select7_law 710 (by decide)) (select8_law 710 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b2 := read _ _ sourceX2_law (xs _ (select2_law 710 (by decide)))
  have b3 := read _ _ sourceX3_law (xs _ (select3_law 710 (by decide)))
  have b7 := read _ _ sourceX7_law (xs _ (select7_law 710 (by decide)))
  have b8 := read _ _ sourceX8_law (xs _ (select8_law 710 (by decide)))
  have b10 := read _ _ sourceX10_law (xs _ (select10_law 710 (by decide)))
  have f := box47_law p d pos b2 b3 b7 b8 b10
  exact ⟨f,east7_law p d pos f b2 b3 b8⟩

theorem win48_law : Wins 1222 := by
  apply ready_law 1222 _ _ _ _ (select2_law 1222 (by decide)) (select3_law 1222 (by decide)) (select7_law 1222 (by decide)) (select8_law 1222 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b2 := read _ _ sourceX2_law (xs _ (select2_law 1222 (by decide)))
  have b3 := read _ _ sourceX3_law (xs _ (select3_law 1222 (by decide)))
  have b7 := read _ _ sourceX7_law (xs _ (select7_law 1222 (by decide)))
  have b8 := read _ _ sourceX8_law (xs _ (select8_law 1222 (by decide)))
  have b11 := read _ _ sourceX11_law (xs _ (select11_law 1222 (by decide)))
  have f := box48_law p d pos b2 b3 b7 b8 b11
  exact ⟨f,east3_law p d pos f b2 b3 b11⟩

theorem win49_law : Wins 1350 := by
  apply ready_law 1350 _ _ _ _ (select2_law 1350 (by decide)) (select3_law 1350 (by decide)) (select7_law 1350 (by decide)) (select9_law 1350 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b2 := read _ _ sourceX2_law (xs _ (select2_law 1350 (by decide)))
  have b3 := read _ _ sourceX3_law (xs _ (select3_law 1350 (by decide)))
  have b7 := read _ _ sourceX7_law (xs _ (select7_law 1350 (by decide)))
  have b9 := read _ _ sourceX9_law (xs _ (select9_law 1350 (by decide)))
  have b11 := read _ _ sourceX11_law (xs _ (select11_law 1350 (by decide)))
  have f := box49_law p d pos b2 b3 b7 b9 b11
  exact ⟨f,east3_law p d pos f b2 b3 b11⟩

theorem win50_law : Wins 1606 := by
  apply ready_law 1606 _ _ _ _ (select2_law 1606 (by decide)) (select3_law 1606 (by decide)) (select7_law 1606 (by decide)) (select10_law 1606 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b2 := read _ _ sourceX2_law (xs _ (select2_law 1606 (by decide)))
  have b3 := read _ _ sourceX3_law (xs _ (select3_law 1606 (by decide)))
  have b7 := read _ _ sourceX7_law (xs _ (select7_law 1606 (by decide)))
  have b10 := read _ _ sourceX10_law (xs _ (select10_law 1606 (by decide)))
  have b11 := read _ _ sourceX11_law (xs _ (select11_law 1606 (by decide)))
  have f := box50_law p d pos b2 b3 b7 b10 b11
  exact ⟨f,east3_law p d pos f b2 b3 b11⟩

theorem win51_law : Wins 1226 := by
  apply ready_law 1226 _ _ _ _ (select2_law 1226 (by decide)) (select4_law 1226 (by decide)) (select7_law 1226 (by decide)) (select8_law 1226 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b2 := read _ _ sourceX2_law (xs _ (select2_law 1226 (by decide)))
  have b4 := read _ _ sourceX4_law (xs _ (select4_law 1226 (by decide)))
  have b7 := read _ _ sourceX7_law (xs _ (select7_law 1226 (by decide)))
  have b8 := read _ _ sourceX8_law (xs _ (select8_law 1226 (by decide)))
  have b11 := read _ _ sourceX11_law (xs _ (select11_law 1226 (by decide)))
  have f := box51_law p d pos b2 b4 b7 b8 b11
  exact ⟨f,east8_law p d pos f b2 b4 b7⟩

theorem win52_law : Wins 1610 := by
  apply ready_law 1610 _ _ _ _ (select2_law 1610 (by decide)) (select4_law 1610 (by decide)) (select7_law 1610 (by decide)) (select10_law 1610 (by decide)) (by norm_num) (by norm_num) (by norm_num)
  intro p d ok rise xs
  have pos : 0<qa d := by simpa [val] using ok 0 le_rfl (by norm_num)
  have read := ExactCell.read_law originX p d parent_law.2.1 ok rise
  have b2 := read _ _ sourceX2_law (xs _ (select2_law 1610 (by decide)))
  have b4 := read _ _ sourceX4_law (xs _ (select4_law 1610 (by decide)))
  have b7 := read _ _ sourceX7_law (xs _ (select7_law 1610 (by decide)))
  have b10 := read _ _ sourceX10_law (xs _ (select10_law 1610 (by decide)))
  have b11 := read _ _ sourceX11_law (xs _ (select11_law 1610 (by decide)))
  have f := box52_law p d pos b2 b4 b7 b10 b11
  exact ⟨f,east8_law p d pos f b2 b4 b7⟩

theorem winners_law (m : Nat) (mem : m∈winners) : Wins m := by
  simp only [winners,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact win1_law
  · exact win2_law
  · exact win3_law
  · exact win4_law
  · exact win5_law
  · exact win6_law
  · exact win7_law
  · exact win8_law
  · exact win9_law
  · exact win10_law
  · exact win11_law
  · exact win12_law
  · exact win13_law
  · exact win14_law
  · exact win15_law
  · exact win16_law
  · exact win17_law
  · exact win18_law
  · exact win19_law
  · exact win20_law
  · exact win21_law
  · exact win22_law
  · exact win23_law
  · exact win24_law
  · exact win25_law
  · exact win26_law
  · exact win27_law
  · exact win28_law
  · exact win29_law
  · exact win30_law
  · exact win31_law
  · exact win32_law
  · exact win33_law
  · exact win34_law
  · exact win35_law
  · exact win36_law
  · exact win37_law
  · exact win38_law
  · exact win39_law
  · exact win40_law
  · exact win41_law
  · exact win42_law
  · exact win43_law
  · exact win44_law
  · exact win45_law
  · exact win46_law
  · exact win47_law
  · exact win48_law
  · exact win49_law
  · exact win50_law
  · exact win51_law
  · exact win52_law
end Winners
