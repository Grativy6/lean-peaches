From Stdlib Require Import ZArith Reals Lra Lia NArith List Bool.
Require Import ClockAlgebra ClockRank Crossings ImageForm FourSigns ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable SwapY FourRivals TileChoice AllFour FineWindows OneAway Survival ExactCell FarSide Landmarks Layouts FieldTest Extrapolate ExtrapolateII ExtrapolateIII ExtrapolateIV.
Import ListNotations.
Open Scope R_scope.
Local Abbreviation K := R.
Local Abbreviation Q := (Quad R).
Local Abbreviation mkQ := (ClockAlgebra.mkQ R).
Local Abbreviation qa := (ClockAlgebra.qa R).
Local Abbreviation qb := (ClockAlgebra.qb R).
Local Abbreviation qc := (ClockAlgebra.qc R).
Local Abbreviation val := (ClockAlgebra.val R Rplus Rmult).
Local Abbreviation cast := IZR.

Local Abbreviation perp := (ImageForm.perp R Rmult Rminus).
Local Abbreviation volume := (ImageForm.volume R Rplus Rmult Rminus).
Local Abbreviation area := (ImageForm.area R Rplus Rmult Rminus).
Local Abbreviation slopeGap := (ImageForm.slopeGap R Rplus Rmult Rminus).



Theorem win1_law : Wins 1547%N.
Proof.
  apply (ready_law 1547%N _ _ _ _ (select1_law 1547%N eq_refl) (select2_law 1547%N eq_refl) (select4_law 1547%N eq_refl) (select10_law 1547%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX1_law (xs _ (select1_law 1547%N eq_refl))) as b1.
  pose proof (read _ _ sourceX2_law (xs _ (select2_law 1547%N eq_refl))) as b2.
  pose proof (read _ _ sourceX4_law (xs _ (select4_law 1547%N eq_refl))) as b4.
  pose proof (read _ _ sourceX10_law (xs _ (select10_law 1547%N eq_refl))) as b10.
  pose proof (read _ _ sourceX11_law (xs _ (select11_law 1547%N eq_refl))) as b11.
  pose proof (box1_law p d pos b1 b2 b4 b10 b11) as f.
  exact (conj f (east2_law p d pos f b1 b2 b11)).
Qed.

Theorem win2_law : Wins 659%N.
Proof.
  apply (ready_law 659%N _ _ _ _ (select1_law 659%N eq_refl) (select2_law 659%N eq_refl) (select5_law 659%N eq_refl) (select8_law 659%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX1_law (xs _ (select1_law 659%N eq_refl))) as b1.
  pose proof (read _ _ sourceX2_law (xs _ (select2_law 659%N eq_refl))) as b2.
  pose proof (read _ _ sourceX5_law (xs _ (select5_law 659%N eq_refl))) as b5.
  pose proof (read _ _ sourceX8_law (xs _ (select8_law 659%N eq_refl))) as b8.
  pose proof (read _ _ sourceX10_law (xs _ (select10_law 659%N eq_refl))) as b10.
  pose proof (box2_law p d pos b1 b2 b5 b8 b10) as f.
  exact (conj f (east4_law p d pos f b1 b8 b10)).
Qed.

Theorem win3_law : Wins 1171%N.
Proof.
  apply (ready_law 1171%N _ _ _ _ (select1_law 1171%N eq_refl) (select2_law 1171%N eq_refl) (select5_law 1171%N eq_refl) (select8_law 1171%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX1_law (xs _ (select1_law 1171%N eq_refl))) as b1.
  pose proof (read _ _ sourceX2_law (xs _ (select2_law 1171%N eq_refl))) as b2.
  pose proof (read _ _ sourceX5_law (xs _ (select5_law 1171%N eq_refl))) as b5.
  pose proof (read _ _ sourceX8_law (xs _ (select8_law 1171%N eq_refl))) as b8.
  pose proof (read _ _ sourceX11_law (xs _ (select11_law 1171%N eq_refl))) as b11.
  pose proof (box3_law p d pos b1 b2 b5 b8 b11) as f.
  exact (conj f (east2_law p d pos f b1 b2 b11)).
Qed.

Theorem win4_law : Wins 1299%N.
Proof.
  apply (ready_law 1299%N _ _ _ _ (select1_law 1299%N eq_refl) (select2_law 1299%N eq_refl) (select5_law 1299%N eq_refl) (select9_law 1299%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX1_law (xs _ (select1_law 1299%N eq_refl))) as b1.
  pose proof (read _ _ sourceX2_law (xs _ (select2_law 1299%N eq_refl))) as b2.
  pose proof (read _ _ sourceX5_law (xs _ (select5_law 1299%N eq_refl))) as b5.
  pose proof (read _ _ sourceX9_law (xs _ (select9_law 1299%N eq_refl))) as b9.
  pose proof (read _ _ sourceX11_law (xs _ (select11_law 1299%N eq_refl))) as b11.
  pose proof (box4_law p d pos b1 b2 b5 b9 b11) as f.
  exact (conj f (east2_law p d pos f b1 b2 b11)).
Qed.

Theorem win5_law : Wins 1555%N.
Proof.
  apply (ready_law 1555%N _ _ _ _ (select1_law 1555%N eq_refl) (select2_law 1555%N eq_refl) (select5_law 1555%N eq_refl) (select10_law 1555%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX1_law (xs _ (select1_law 1555%N eq_refl))) as b1.
  pose proof (read _ _ sourceX2_law (xs _ (select2_law 1555%N eq_refl))) as b2.
  pose proof (read _ _ sourceX5_law (xs _ (select5_law 1555%N eq_refl))) as b5.
  pose proof (read _ _ sourceX10_law (xs _ (select10_law 1555%N eq_refl))) as b10.
  pose proof (read _ _ sourceX11_law (xs _ (select11_law 1555%N eq_refl))) as b11.
  pose proof (box5_law p d pos b1 b2 b5 b10 b11) as f.
  exact (conj f (east2_law p d pos f b1 b2 b11)).
Qed.

Theorem win6_law : Wins 1187%N.
Proof.
  apply (ready_law 1187%N _ _ _ _ (select1_law 1187%N eq_refl) (select2_law 1187%N eq_refl) (select6_law 1187%N eq_refl) (select8_law 1187%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX1_law (xs _ (select1_law 1187%N eq_refl))) as b1.
  pose proof (read _ _ sourceX2_law (xs _ (select2_law 1187%N eq_refl))) as b2.
  pose proof (read _ _ sourceX6_law (xs _ (select6_law 1187%N eq_refl))) as b6.
  pose proof (read _ _ sourceX8_law (xs _ (select8_law 1187%N eq_refl))) as b8.
  pose proof (read _ _ sourceX11_law (xs _ (select11_law 1187%N eq_refl))) as b11.
  pose proof (box6_law p d pos b1 b2 b6 b8 b11) as f.
  exact (conj f (east2_law p d pos f b1 b2 b11)).
Qed.

Theorem win7_law : Wins 1315%N.
Proof.
  apply (ready_law 1315%N _ _ _ _ (select1_law 1315%N eq_refl) (select2_law 1315%N eq_refl) (select6_law 1315%N eq_refl) (select9_law 1315%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX1_law (xs _ (select1_law 1315%N eq_refl))) as b1.
  pose proof (read _ _ sourceX2_law (xs _ (select2_law 1315%N eq_refl))) as b2.
  pose proof (read _ _ sourceX6_law (xs _ (select6_law 1315%N eq_refl))) as b6.
  pose proof (read _ _ sourceX9_law (xs _ (select9_law 1315%N eq_refl))) as b9.
  pose proof (read _ _ sourceX11_law (xs _ (select11_law 1315%N eq_refl))) as b11.
  pose proof (box7_law p d pos b1 b2 b6 b9 b11) as f.
  exact (conj f (east2_law p d pos f b1 b2 b11)).
Qed.

Theorem win8_law : Wins 1571%N.
Proof.
  apply (ready_law 1571%N _ _ _ _ (select1_law 1571%N eq_refl) (select2_law 1571%N eq_refl) (select6_law 1571%N eq_refl) (select10_law 1571%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX1_law (xs _ (select1_law 1571%N eq_refl))) as b1.
  pose proof (read _ _ sourceX2_law (xs _ (select2_law 1571%N eq_refl))) as b2.
  pose proof (read _ _ sourceX6_law (xs _ (select6_law 1571%N eq_refl))) as b6.
  pose proof (read _ _ sourceX10_law (xs _ (select10_law 1571%N eq_refl))) as b10.
  pose proof (read _ _ sourceX11_law (xs _ (select11_law 1571%N eq_refl))) as b11.
  pose proof (box8_law p d pos b1 b2 b6 b10 b11) as f.
  exact (conj f (east2_law p d pos f b1 b2 b11)).
Qed.

Theorem win9_law : Wins 707%N.
Proof.
  apply (ready_law 707%N _ _ _ _ (select1_law 707%N eq_refl) (select2_law 707%N eq_refl) (select7_law 707%N eq_refl) (select8_law 707%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX1_law (xs _ (select1_law 707%N eq_refl))) as b1.
  pose proof (read _ _ sourceX2_law (xs _ (select2_law 707%N eq_refl))) as b2.
  pose proof (read _ _ sourceX7_law (xs _ (select7_law 707%N eq_refl))) as b7.
  pose proof (read _ _ sourceX8_law (xs _ (select8_law 707%N eq_refl))) as b8.
  pose proof (read _ _ sourceX10_law (xs _ (select10_law 707%N eq_refl))) as b10.
  pose proof (box9_law p d pos b1 b2 b7 b8 b10) as f.
  exact (conj f (east4_law p d pos f b1 b8 b10)).
Qed.

Theorem win10_law : Wins 1219%N.
Proof.
  apply (ready_law 1219%N _ _ _ _ (select1_law 1219%N eq_refl) (select2_law 1219%N eq_refl) (select7_law 1219%N eq_refl) (select8_law 1219%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX1_law (xs _ (select1_law 1219%N eq_refl))) as b1.
  pose proof (read _ _ sourceX2_law (xs _ (select2_law 1219%N eq_refl))) as b2.
  pose proof (read _ _ sourceX7_law (xs _ (select7_law 1219%N eq_refl))) as b7.
  pose proof (read _ _ sourceX8_law (xs _ (select8_law 1219%N eq_refl))) as b8.
  pose proof (read _ _ sourceX11_law (xs _ (select11_law 1219%N eq_refl))) as b11.
  pose proof (box10_law p d pos b1 b2 b7 b8 b11) as f.
  exact (conj f (east2_law p d pos f b1 b2 b11)).
Qed.

Theorem win11_law : Wins 1347%N.
Proof.
  apply (ready_law 1347%N _ _ _ _ (select1_law 1347%N eq_refl) (select2_law 1347%N eq_refl) (select7_law 1347%N eq_refl) (select9_law 1347%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX1_law (xs _ (select1_law 1347%N eq_refl))) as b1.
  pose proof (read _ _ sourceX2_law (xs _ (select2_law 1347%N eq_refl))) as b2.
  pose proof (read _ _ sourceX7_law (xs _ (select7_law 1347%N eq_refl))) as b7.
  pose proof (read _ _ sourceX9_law (xs _ (select9_law 1347%N eq_refl))) as b9.
  pose proof (read _ _ sourceX11_law (xs _ (select11_law 1347%N eq_refl))) as b11.
  pose proof (box11_law p d pos b1 b2 b7 b9 b11) as f.
  exact (conj f (east2_law p d pos f b1 b2 b11)).
Qed.

Theorem win12_law : Wins 1603%N.
Proof.
  apply (ready_law 1603%N _ _ _ _ (select1_law 1603%N eq_refl) (select2_law 1603%N eq_refl) (select7_law 1603%N eq_refl) (select10_law 1603%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX1_law (xs _ (select1_law 1603%N eq_refl))) as b1.
  pose proof (read _ _ sourceX2_law (xs _ (select2_law 1603%N eq_refl))) as b2.
  pose proof (read _ _ sourceX7_law (xs _ (select7_law 1603%N eq_refl))) as b7.
  pose proof (read _ _ sourceX10_law (xs _ (select10_law 1603%N eq_refl))) as b10.
  pose proof (read _ _ sourceX11_law (xs _ (select11_law 1603%N eq_refl))) as b11.
  pose proof (box12_law p d pos b1 b2 b7 b10 b11) as f.
  exact (conj f (east2_law p d pos f b1 b2 b11)).
Qed.

Theorem win13_law : Wins 1667%N.
Proof.
  apply (ready_law 1667%N _ _ _ _ (select1_law 1667%N eq_refl) (select2_law 1667%N eq_refl) (select8_law 1667%N eq_refl) (select10_law 1667%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX1_law (xs _ (select1_law 1667%N eq_refl))) as b1.
  pose proof (read _ _ sourceX2_law (xs _ (select2_law 1667%N eq_refl))) as b2.
  pose proof (read _ _ sourceX8_law (xs _ (select8_law 1667%N eq_refl))) as b8.
  pose proof (read _ _ sourceX10_law (xs _ (select10_law 1667%N eq_refl))) as b10.
  pose proof (read _ _ sourceX11_law (xs _ (select11_law 1667%N eq_refl))) as b11.
  pose proof (box13_law p d pos b1 b2 b8 b10 b11) as f.
  exact (conj f (east2_law p d pos f b1 b2 b11)).
Qed.

Theorem win14_law : Wins 653%N.
Proof.
  apply (ready_law 653%N _ _ _ _ (select1_law 653%N eq_refl) (select3_law 653%N eq_refl) (select4_law 653%N eq_refl) (select8_law 653%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX1_law (xs _ (select1_law 653%N eq_refl))) as b1.
  pose proof (read _ _ sourceX3_law (xs _ (select3_law 653%N eq_refl))) as b3.
  pose proof (read _ _ sourceX4_law (xs _ (select4_law 653%N eq_refl))) as b4.
  pose proof (read _ _ sourceX8_law (xs _ (select8_law 653%N eq_refl))) as b8.
  pose proof (read _ _ sourceX10_law (xs _ (select10_law 653%N eq_refl))) as b10.
  pose proof (box14_law p d pos b1 b3 b4 b8 b10) as f.
  exact (conj f (east4_law p d pos f b1 b8 b10)).
Qed.

Theorem win15_law : Wins 1165%N.
Proof.
  apply (ready_law 1165%N _ _ _ _ (select1_law 1165%N eq_refl) (select3_law 1165%N eq_refl) (select4_law 1165%N eq_refl) (select8_law 1165%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX1_law (xs _ (select1_law 1165%N eq_refl))) as b1.
  pose proof (read _ _ sourceX3_law (xs _ (select3_law 1165%N eq_refl))) as b3.
  pose proof (read _ _ sourceX4_law (xs _ (select4_law 1165%N eq_refl))) as b4.
  pose proof (read _ _ sourceX8_law (xs _ (select8_law 1165%N eq_refl))) as b8.
  pose proof (read _ _ sourceX11_law (xs _ (select11_law 1165%N eq_refl))) as b11.
  pose proof (box15_law p d pos b1 b3 b4 b8 b11) as f.
  exact (conj f (east1_law p d pos f b1 b3 b11)).
Qed.

Theorem win16_law : Wins 1293%N.
Proof.
  apply (ready_law 1293%N _ _ _ _ (select1_law 1293%N eq_refl) (select3_law 1293%N eq_refl) (select4_law 1293%N eq_refl) (select9_law 1293%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX1_law (xs _ (select1_law 1293%N eq_refl))) as b1.
  pose proof (read _ _ sourceX3_law (xs _ (select3_law 1293%N eq_refl))) as b3.
  pose proof (read _ _ sourceX4_law (xs _ (select4_law 1293%N eq_refl))) as b4.
  pose proof (read _ _ sourceX9_law (xs _ (select9_law 1293%N eq_refl))) as b9.
  pose proof (read _ _ sourceX11_law (xs _ (select11_law 1293%N eq_refl))) as b11.
  pose proof (box16_law p d pos b1 b3 b4 b9 b11) as f.
  exact (conj f (east1_law p d pos f b1 b3 b11)).
Qed.

Theorem win17_law : Wins 1549%N.
Proof.
  apply (ready_law 1549%N _ _ _ _ (select1_law 1549%N eq_refl) (select3_law 1549%N eq_refl) (select4_law 1549%N eq_refl) (select10_law 1549%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX1_law (xs _ (select1_law 1549%N eq_refl))) as b1.
  pose proof (read _ _ sourceX3_law (xs _ (select3_law 1549%N eq_refl))) as b3.
  pose proof (read _ _ sourceX4_law (xs _ (select4_law 1549%N eq_refl))) as b4.
  pose proof (read _ _ sourceX10_law (xs _ (select10_law 1549%N eq_refl))) as b10.
  pose proof (read _ _ sourceX11_law (xs _ (select11_law 1549%N eq_refl))) as b11.
  pose proof (box17_law p d pos b1 b3 b4 b10 b11) as f.
  exact (conj f (east1_law p d pos f b1 b3 b11)).
Qed.

Theorem win18_law : Wins 1109%N.
Proof.
  apply (ready_law 1109%N _ _ _ _ (select1_law 1109%N eq_refl) (select3_law 1109%N eq_refl) (select5_law 1109%N eq_refl) (select7_law 1109%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX1_law (xs _ (select1_law 1109%N eq_refl))) as b1.
  pose proof (read _ _ sourceX3_law (xs _ (select3_law 1109%N eq_refl))) as b3.
  pose proof (read _ _ sourceX5_law (xs _ (select5_law 1109%N eq_refl))) as b5.
  pose proof (read _ _ sourceX7_law (xs _ (select7_law 1109%N eq_refl))) as b7.
  pose proof (read _ _ sourceX11_law (xs _ (select11_law 1109%N eq_refl))) as b11.
  pose proof (box18_law p d pos b1 b3 b5 b7 b11) as f.
  exact (conj f (east1_law p d pos f b1 b3 b11)).
Qed.

Theorem win19_law : Wins 405%N.
Proof.
  apply (ready_law 405%N _ _ _ _ (select1_law 405%N eq_refl) (select3_law 405%N eq_refl) (select5_law 405%N eq_refl) (select8_law 405%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX1_law (xs _ (select1_law 405%N eq_refl))) as b1.
  pose proof (read _ _ sourceX3_law (xs _ (select3_law 405%N eq_refl))) as b3.
  pose proof (read _ _ sourceX5_law (xs _ (select5_law 405%N eq_refl))) as b5.
  pose proof (read _ _ sourceX8_law (xs _ (select8_law 405%N eq_refl))) as b8.
  pose proof (read _ _ sourceX9_law (xs _ (select9_law 405%N eq_refl))) as b9.
  pose proof (box19_law p d pos b1 b3 b5 b8 b9) as f.
  exact (conj f (east6_law p d pos f b1 b3 b5)).
Qed.

Theorem win20_law : Wins 661%N.
Proof.
  apply (ready_law 661%N _ _ _ _ (select1_law 661%N eq_refl) (select3_law 661%N eq_refl) (select5_law 661%N eq_refl) (select8_law 661%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX1_law (xs _ (select1_law 661%N eq_refl))) as b1.
  pose proof (read _ _ sourceX3_law (xs _ (select3_law 661%N eq_refl))) as b3.
  pose proof (read _ _ sourceX5_law (xs _ (select5_law 661%N eq_refl))) as b5.
  pose proof (read _ _ sourceX8_law (xs _ (select8_law 661%N eq_refl))) as b8.
  pose proof (read _ _ sourceX10_law (xs _ (select10_law 661%N eq_refl))) as b10.
  pose proof (box20_law p d pos b1 b3 b5 b8 b10) as f.
  exact (conj f (east4_law p d pos f b1 b8 b10)).
Qed.

Theorem win21_law : Wins 1173%N.
Proof.
  apply (ready_law 1173%N _ _ _ _ (select1_law 1173%N eq_refl) (select3_law 1173%N eq_refl) (select5_law 1173%N eq_refl) (select8_law 1173%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX1_law (xs _ (select1_law 1173%N eq_refl))) as b1.
  pose proof (read _ _ sourceX3_law (xs _ (select3_law 1173%N eq_refl))) as b3.
  pose proof (read _ _ sourceX5_law (xs _ (select5_law 1173%N eq_refl))) as b5.
  pose proof (read _ _ sourceX8_law (xs _ (select8_law 1173%N eq_refl))) as b8.
  pose proof (read _ _ sourceX11_law (xs _ (select11_law 1173%N eq_refl))) as b11.
  pose proof (box21_law p d pos b1 b3 b5 b8 b11) as f.
  exact (conj f (east1_law p d pos f b1 b3 b11)).
Qed.

Theorem win22_law : Wins 789%N.
Proof.
  apply (ready_law 789%N _ _ _ _ (select1_law 789%N eq_refl) (select3_law 789%N eq_refl) (select5_law 789%N eq_refl) (select9_law 789%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX1_law (xs _ (select1_law 789%N eq_refl))) as b1.
  pose proof (read _ _ sourceX3_law (xs _ (select3_law 789%N eq_refl))) as b3.
  pose proof (read _ _ sourceX5_law (xs _ (select5_law 789%N eq_refl))) as b5.
  pose proof (read _ _ sourceX9_law (xs _ (select9_law 789%N eq_refl))) as b9.
  pose proof (read _ _ sourceX10_law (xs _ (select10_law 789%N eq_refl))) as b10.
  pose proof (box22_law p d pos b1 b3 b5 b9 b10) as f.
  exact (conj f (east6_law p d pos f b1 b3 b5)).
Qed.

Theorem win23_law : Wins 1301%N.
Proof.
  apply (ready_law 1301%N _ _ _ _ (select1_law 1301%N eq_refl) (select3_law 1301%N eq_refl) (select5_law 1301%N eq_refl) (select9_law 1301%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX1_law (xs _ (select1_law 1301%N eq_refl))) as b1.
  pose proof (read _ _ sourceX3_law (xs _ (select3_law 1301%N eq_refl))) as b3.
  pose proof (read _ _ sourceX5_law (xs _ (select5_law 1301%N eq_refl))) as b5.
  pose proof (read _ _ sourceX9_law (xs _ (select9_law 1301%N eq_refl))) as b9.
  pose proof (read _ _ sourceX11_law (xs _ (select11_law 1301%N eq_refl))) as b11.
  pose proof (box23_law p d pos b1 b3 b5 b9 b11) as f.
  exact (conj f (east1_law p d pos f b1 b3 b11)).
Qed.

Theorem win24_law : Wins 1557%N.
Proof.
  apply (ready_law 1557%N _ _ _ _ (select1_law 1557%N eq_refl) (select3_law 1557%N eq_refl) (select5_law 1557%N eq_refl) (select10_law 1557%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX1_law (xs _ (select1_law 1557%N eq_refl))) as b1.
  pose proof (read _ _ sourceX3_law (xs _ (select3_law 1557%N eq_refl))) as b3.
  pose proof (read _ _ sourceX5_law (xs _ (select5_law 1557%N eq_refl))) as b5.
  pose proof (read _ _ sourceX10_law (xs _ (select10_law 1557%N eq_refl))) as b10.
  pose proof (read _ _ sourceX11_law (xs _ (select11_law 1557%N eq_refl))) as b11.
  pose proof (box24_law p d pos b1 b3 b5 b10 b11) as f.
  exact (conj f (east1_law p d pos f b1 b3 b11)).
Qed.

Theorem win25_law : Wins 677%N.
Proof.
  apply (ready_law 677%N _ _ _ _ (select1_law 677%N eq_refl) (select3_law 677%N eq_refl) (select6_law 677%N eq_refl) (select8_law 677%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX1_law (xs _ (select1_law 677%N eq_refl))) as b1.
  pose proof (read _ _ sourceX3_law (xs _ (select3_law 677%N eq_refl))) as b3.
  pose proof (read _ _ sourceX6_law (xs _ (select6_law 677%N eq_refl))) as b6.
  pose proof (read _ _ sourceX8_law (xs _ (select8_law 677%N eq_refl))) as b8.
  pose proof (read _ _ sourceX10_law (xs _ (select10_law 677%N eq_refl))) as b10.
  pose proof (box25_law p d pos b1 b3 b6 b8 b10) as f.
  exact (conj f (east4_law p d pos f b1 b8 b10)).
Qed.

Theorem win26_law : Wins 1189%N.
Proof.
  apply (ready_law 1189%N _ _ _ _ (select1_law 1189%N eq_refl) (select3_law 1189%N eq_refl) (select6_law 1189%N eq_refl) (select8_law 1189%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX1_law (xs _ (select1_law 1189%N eq_refl))) as b1.
  pose proof (read _ _ sourceX3_law (xs _ (select3_law 1189%N eq_refl))) as b3.
  pose proof (read _ _ sourceX6_law (xs _ (select6_law 1189%N eq_refl))) as b6.
  pose proof (read _ _ sourceX8_law (xs _ (select8_law 1189%N eq_refl))) as b8.
  pose proof (read _ _ sourceX11_law (xs _ (select11_law 1189%N eq_refl))) as b11.
  pose proof (box26_law p d pos b1 b3 b6 b8 b11) as f.
  exact (conj f (east1_law p d pos f b1 b3 b11)).
Qed.

Theorem win27_law : Wins 1317%N.
Proof.
  apply (ready_law 1317%N _ _ _ _ (select1_law 1317%N eq_refl) (select3_law 1317%N eq_refl) (select6_law 1317%N eq_refl) (select9_law 1317%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX1_law (xs _ (select1_law 1317%N eq_refl))) as b1.
  pose proof (read _ _ sourceX3_law (xs _ (select3_law 1317%N eq_refl))) as b3.
  pose proof (read _ _ sourceX6_law (xs _ (select6_law 1317%N eq_refl))) as b6.
  pose proof (read _ _ sourceX9_law (xs _ (select9_law 1317%N eq_refl))) as b9.
  pose proof (read _ _ sourceX11_law (xs _ (select11_law 1317%N eq_refl))) as b11.
  pose proof (box27_law p d pos b1 b3 b6 b9 b11) as f.
  exact (conj f (east1_law p d pos f b1 b3 b11)).
Qed.

Theorem win28_law : Wins 1573%N.
Proof.
  apply (ready_law 1573%N _ _ _ _ (select1_law 1573%N eq_refl) (select3_law 1573%N eq_refl) (select6_law 1573%N eq_refl) (select10_law 1573%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX1_law (xs _ (select1_law 1573%N eq_refl))) as b1.
  pose proof (read _ _ sourceX3_law (xs _ (select3_law 1573%N eq_refl))) as b3.
  pose proof (read _ _ sourceX6_law (xs _ (select6_law 1573%N eq_refl))) as b6.
  pose proof (read _ _ sourceX10_law (xs _ (select10_law 1573%N eq_refl))) as b10.
  pose proof (read _ _ sourceX11_law (xs _ (select11_law 1573%N eq_refl))) as b11.
  pose proof (box28_law p d pos b1 b3 b6 b10 b11) as f.
  exact (conj f (east1_law p d pos f b1 b3 b11)).
Qed.

Theorem win29_law : Wins 709%N.
Proof.
  apply (ready_law 709%N _ _ _ _ (select1_law 709%N eq_refl) (select3_law 709%N eq_refl) (select7_law 709%N eq_refl) (select8_law 709%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX1_law (xs _ (select1_law 709%N eq_refl))) as b1.
  pose proof (read _ _ sourceX3_law (xs _ (select3_law 709%N eq_refl))) as b3.
  pose proof (read _ _ sourceX7_law (xs _ (select7_law 709%N eq_refl))) as b7.
  pose proof (read _ _ sourceX8_law (xs _ (select8_law 709%N eq_refl))) as b8.
  pose proof (read _ _ sourceX10_law (xs _ (select10_law 709%N eq_refl))) as b10.
  pose proof (box29_law p d pos b1 b3 b7 b8 b10) as f.
  exact (conj f (east4_law p d pos f b1 b8 b10)).
Qed.

Theorem win30_law : Wins 1221%N.
Proof.
  apply (ready_law 1221%N _ _ _ _ (select1_law 1221%N eq_refl) (select3_law 1221%N eq_refl) (select7_law 1221%N eq_refl) (select8_law 1221%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX1_law (xs _ (select1_law 1221%N eq_refl))) as b1.
  pose proof (read _ _ sourceX3_law (xs _ (select3_law 1221%N eq_refl))) as b3.
  pose proof (read _ _ sourceX7_law (xs _ (select7_law 1221%N eq_refl))) as b7.
  pose proof (read _ _ sourceX8_law (xs _ (select8_law 1221%N eq_refl))) as b8.
  pose proof (read _ _ sourceX11_law (xs _ (select11_law 1221%N eq_refl))) as b11.
  pose proof (box30_law p d pos b1 b3 b7 b8 b11) as f.
  exact (conj f (east1_law p d pos f b1 b3 b11)).
Qed.

Theorem win31_law : Wins 1349%N.
Proof.
  apply (ready_law 1349%N _ _ _ _ (select1_law 1349%N eq_refl) (select3_law 1349%N eq_refl) (select7_law 1349%N eq_refl) (select9_law 1349%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX1_law (xs _ (select1_law 1349%N eq_refl))) as b1.
  pose proof (read _ _ sourceX3_law (xs _ (select3_law 1349%N eq_refl))) as b3.
  pose proof (read _ _ sourceX7_law (xs _ (select7_law 1349%N eq_refl))) as b7.
  pose proof (read _ _ sourceX9_law (xs _ (select9_law 1349%N eq_refl))) as b9.
  pose proof (read _ _ sourceX11_law (xs _ (select11_law 1349%N eq_refl))) as b11.
  pose proof (box31_law p d pos b1 b3 b7 b9 b11) as f.
  exact (conj f (east1_law p d pos f b1 b3 b11)).
Qed.

Theorem win32_law : Wins 1605%N.
Proof.
  apply (ready_law 1605%N _ _ _ _ (select1_law 1605%N eq_refl) (select3_law 1605%N eq_refl) (select7_law 1605%N eq_refl) (select10_law 1605%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX1_law (xs _ (select1_law 1605%N eq_refl))) as b1.
  pose proof (read _ _ sourceX3_law (xs _ (select3_law 1605%N eq_refl))) as b3.
  pose proof (read _ _ sourceX7_law (xs _ (select7_law 1605%N eq_refl))) as b7.
  pose proof (read _ _ sourceX10_law (xs _ (select10_law 1605%N eq_refl))) as b10.
  pose proof (read _ _ sourceX11_law (xs _ (select11_law 1605%N eq_refl))) as b11.
  pose proof (box32_law p d pos b1 b3 b7 b10 b11) as f.
  exact (conj f (east1_law p d pos f b1 b3 b11)).
Qed.

Theorem win33_law : Wins 1669%N.
Proof.
  apply (ready_law 1669%N _ _ _ _ (select1_law 1669%N eq_refl) (select3_law 1669%N eq_refl) (select8_law 1669%N eq_refl) (select10_law 1669%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX1_law (xs _ (select1_law 1669%N eq_refl))) as b1.
  pose proof (read _ _ sourceX3_law (xs _ (select3_law 1669%N eq_refl))) as b3.
  pose proof (read _ _ sourceX8_law (xs _ (select8_law 1669%N eq_refl))) as b8.
  pose proof (read _ _ sourceX10_law (xs _ (select10_law 1669%N eq_refl))) as b10.
  pose proof (read _ _ sourceX11_law (xs _ (select11_law 1669%N eq_refl))) as b11.
  pose proof (box33_law p d pos b1 b3 b8 b10 b11) as f.
  exact (conj f (east1_law p d pos f b1 b3 b11)).
Qed.

Theorem win34_law : Wins 1561%N.
Proof.
  apply (ready_law 1561%N _ _ _ _ (select1_law 1561%N eq_refl) (select4_law 1561%N eq_refl) (select5_law 1561%N eq_refl) (select10_law 1561%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX1_law (xs _ (select1_law 1561%N eq_refl))) as b1.
  pose proof (read _ _ sourceX4_law (xs _ (select4_law 1561%N eq_refl))) as b4.
  pose proof (read _ _ sourceX5_law (xs _ (select5_law 1561%N eq_refl))) as b5.
  pose proof (read _ _ sourceX10_law (xs _ (select10_law 1561%N eq_refl))) as b10.
  pose proof (read _ _ sourceX11_law (xs _ (select11_law 1561%N eq_refl))) as b11.
  pose proof (box34_law p d pos b1 b4 b5 b10 b11) as f.
  exact (conj f (east5_law p d pos f b1 b4 b11)).
Qed.

Theorem win35_law : Wins 1577%N.
Proof.
  apply (ready_law 1577%N _ _ _ _ (select1_law 1577%N eq_refl) (select4_law 1577%N eq_refl) (select6_law 1577%N eq_refl) (select10_law 1577%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX1_law (xs _ (select1_law 1577%N eq_refl))) as b1.
  pose proof (read _ _ sourceX4_law (xs _ (select4_law 1577%N eq_refl))) as b4.
  pose proof (read _ _ sourceX6_law (xs _ (select6_law 1577%N eq_refl))) as b6.
  pose proof (read _ _ sourceX10_law (xs _ (select10_law 1577%N eq_refl))) as b10.
  pose proof (read _ _ sourceX11_law (xs _ (select11_law 1577%N eq_refl))) as b11.
  pose proof (box35_law p d pos b1 b4 b6 b10 b11) as f.
  exact (conj f (east5_law p d pos f b1 b4 b11)).
Qed.

Theorem win36_law : Wins 1225%N.
Proof.
  apply (ready_law 1225%N _ _ _ _ (select1_law 1225%N eq_refl) (select4_law 1225%N eq_refl) (select7_law 1225%N eq_refl) (select8_law 1225%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX1_law (xs _ (select1_law 1225%N eq_refl))) as b1.
  pose proof (read _ _ sourceX4_law (xs _ (select4_law 1225%N eq_refl))) as b4.
  pose proof (read _ _ sourceX7_law (xs _ (select7_law 1225%N eq_refl))) as b7.
  pose proof (read _ _ sourceX8_law (xs _ (select8_law 1225%N eq_refl))) as b8.
  pose proof (read _ _ sourceX11_law (xs _ (select11_law 1225%N eq_refl))) as b11.
  pose proof (box36_law p d pos b1 b4 b7 b8 b11) as f.
  exact (conj f (east5_law p d pos f b1 b4 b11)).
Qed.

Theorem win37_law : Wins 1353%N.
Proof.
  apply (ready_law 1353%N _ _ _ _ (select1_law 1353%N eq_refl) (select4_law 1353%N eq_refl) (select7_law 1353%N eq_refl) (select9_law 1353%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX1_law (xs _ (select1_law 1353%N eq_refl))) as b1.
  pose proof (read _ _ sourceX4_law (xs _ (select4_law 1353%N eq_refl))) as b4.
  pose proof (read _ _ sourceX7_law (xs _ (select7_law 1353%N eq_refl))) as b7.
  pose proof (read _ _ sourceX9_law (xs _ (select9_law 1353%N eq_refl))) as b9.
  pose proof (read _ _ sourceX11_law (xs _ (select11_law 1353%N eq_refl))) as b11.
  pose proof (box37_law p d pos b1 b4 b7 b9 b11) as f.
  exact (conj f (east5_law p d pos f b1 b4 b11)).
Qed.

Theorem win38_law : Wins 1609%N.
Proof.
  apply (ready_law 1609%N _ _ _ _ (select1_law 1609%N eq_refl) (select4_law 1609%N eq_refl) (select7_law 1609%N eq_refl) (select10_law 1609%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX1_law (xs _ (select1_law 1609%N eq_refl))) as b1.
  pose proof (read _ _ sourceX4_law (xs _ (select4_law 1609%N eq_refl))) as b4.
  pose proof (read _ _ sourceX7_law (xs _ (select7_law 1609%N eq_refl))) as b7.
  pose proof (read _ _ sourceX10_law (xs _ (select10_law 1609%N eq_refl))) as b10.
  pose proof (read _ _ sourceX11_law (xs _ (select11_law 1609%N eq_refl))) as b11.
  pose proof (box38_law p d pos b1 b4 b7 b10 b11) as f.
  exact (conj f (east5_law p d pos f b1 b4 b11)).
Qed.

Theorem win39_law : Wins 1617%N.
Proof.
  apply (ready_law 1617%N _ _ _ _ (select1_law 1617%N eq_refl) (select5_law 1617%N eq_refl) (select7_law 1617%N eq_refl) (select10_law 1617%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX1_law (xs _ (select1_law 1617%N eq_refl))) as b1.
  pose proof (read _ _ sourceX5_law (xs _ (select5_law 1617%N eq_refl))) as b5.
  pose proof (read _ _ sourceX7_law (xs _ (select7_law 1617%N eq_refl))) as b7.
  pose proof (read _ _ sourceX10_law (xs _ (select10_law 1617%N eq_refl))) as b10.
  pose proof (read _ _ sourceX11_law (xs _ (select11_law 1617%N eq_refl))) as b11.
  pose proof (box39_law p d pos b1 b5 b7 b10 b11) as f.
  exact (conj f (east9_law p d pos f b1 b5 b7)).
Qed.

Theorem win40_law : Wins 662%N.
Proof.
  apply (ready_law 662%N _ _ _ _ (select2_law 662%N eq_refl) (select3_law 662%N eq_refl) (select5_law 662%N eq_refl) (select8_law 662%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX2_law (xs _ (select2_law 662%N eq_refl))) as b2.
  pose proof (read _ _ sourceX3_law (xs _ (select3_law 662%N eq_refl))) as b3.
  pose proof (read _ _ sourceX5_law (xs _ (select5_law 662%N eq_refl))) as b5.
  pose proof (read _ _ sourceX8_law (xs _ (select8_law 662%N eq_refl))) as b8.
  pose proof (read _ _ sourceX10_law (xs _ (select10_law 662%N eq_refl))) as b10.
  pose proof (box40_law p d pos b2 b3 b5 b8 b10) as f.
  exact (conj f (east7_law p d pos f b2 b3 b8)).
Qed.

Theorem win41_law : Wins 1174%N.
Proof.
  apply (ready_law 1174%N _ _ _ _ (select2_law 1174%N eq_refl) (select3_law 1174%N eq_refl) (select5_law 1174%N eq_refl) (select8_law 1174%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX2_law (xs _ (select2_law 1174%N eq_refl))) as b2.
  pose proof (read _ _ sourceX3_law (xs _ (select3_law 1174%N eq_refl))) as b3.
  pose proof (read _ _ sourceX5_law (xs _ (select5_law 1174%N eq_refl))) as b5.
  pose proof (read _ _ sourceX8_law (xs _ (select8_law 1174%N eq_refl))) as b8.
  pose proof (read _ _ sourceX11_law (xs _ (select11_law 1174%N eq_refl))) as b11.
  pose proof (box41_law p d pos b2 b3 b5 b8 b11) as f.
  exact (conj f (east3_law p d pos f b2 b3 b11)).
Qed.

Theorem win42_law : Wins 1302%N.
Proof.
  apply (ready_law 1302%N _ _ _ _ (select2_law 1302%N eq_refl) (select3_law 1302%N eq_refl) (select5_law 1302%N eq_refl) (select9_law 1302%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX2_law (xs _ (select2_law 1302%N eq_refl))) as b2.
  pose proof (read _ _ sourceX3_law (xs _ (select3_law 1302%N eq_refl))) as b3.
  pose proof (read _ _ sourceX5_law (xs _ (select5_law 1302%N eq_refl))) as b5.
  pose proof (read _ _ sourceX9_law (xs _ (select9_law 1302%N eq_refl))) as b9.
  pose proof (read _ _ sourceX11_law (xs _ (select11_law 1302%N eq_refl))) as b11.
  pose proof (box42_law p d pos b2 b3 b5 b9 b11) as f.
  exact (conj f (east3_law p d pos f b2 b3 b11)).
Qed.

Theorem win43_law : Wins 1558%N.
Proof.
  apply (ready_law 1558%N _ _ _ _ (select2_law 1558%N eq_refl) (select3_law 1558%N eq_refl) (select5_law 1558%N eq_refl) (select10_law 1558%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX2_law (xs _ (select2_law 1558%N eq_refl))) as b2.
  pose proof (read _ _ sourceX3_law (xs _ (select3_law 1558%N eq_refl))) as b3.
  pose proof (read _ _ sourceX5_law (xs _ (select5_law 1558%N eq_refl))) as b5.
  pose proof (read _ _ sourceX10_law (xs _ (select10_law 1558%N eq_refl))) as b10.
  pose proof (read _ _ sourceX11_law (xs _ (select11_law 1558%N eq_refl))) as b11.
  pose proof (box43_law p d pos b2 b3 b5 b10 b11) as f.
  exact (conj f (east3_law p d pos f b2 b3 b11)).
Qed.

Theorem win44_law : Wins 1190%N.
Proof.
  apply (ready_law 1190%N _ _ _ _ (select2_law 1190%N eq_refl) (select3_law 1190%N eq_refl) (select6_law 1190%N eq_refl) (select8_law 1190%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX2_law (xs _ (select2_law 1190%N eq_refl))) as b2.
  pose proof (read _ _ sourceX3_law (xs _ (select3_law 1190%N eq_refl))) as b3.
  pose proof (read _ _ sourceX6_law (xs _ (select6_law 1190%N eq_refl))) as b6.
  pose proof (read _ _ sourceX8_law (xs _ (select8_law 1190%N eq_refl))) as b8.
  pose proof (read _ _ sourceX11_law (xs _ (select11_law 1190%N eq_refl))) as b11.
  pose proof (box44_law p d pos b2 b3 b6 b8 b11) as f.
  exact (conj f (east3_law p d pos f b2 b3 b11)).
Qed.

Theorem win45_law : Wins 1318%N.
Proof.
  apply (ready_law 1318%N _ _ _ _ (select2_law 1318%N eq_refl) (select3_law 1318%N eq_refl) (select6_law 1318%N eq_refl) (select9_law 1318%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX2_law (xs _ (select2_law 1318%N eq_refl))) as b2.
  pose proof (read _ _ sourceX3_law (xs _ (select3_law 1318%N eq_refl))) as b3.
  pose proof (read _ _ sourceX6_law (xs _ (select6_law 1318%N eq_refl))) as b6.
  pose proof (read _ _ sourceX9_law (xs _ (select9_law 1318%N eq_refl))) as b9.
  pose proof (read _ _ sourceX11_law (xs _ (select11_law 1318%N eq_refl))) as b11.
  pose proof (box45_law p d pos b2 b3 b6 b9 b11) as f.
  exact (conj f (east3_law p d pos f b2 b3 b11)).
Qed.

Theorem win46_law : Wins 1574%N.
Proof.
  apply (ready_law 1574%N _ _ _ _ (select2_law 1574%N eq_refl) (select3_law 1574%N eq_refl) (select6_law 1574%N eq_refl) (select10_law 1574%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX2_law (xs _ (select2_law 1574%N eq_refl))) as b2.
  pose proof (read _ _ sourceX3_law (xs _ (select3_law 1574%N eq_refl))) as b3.
  pose proof (read _ _ sourceX6_law (xs _ (select6_law 1574%N eq_refl))) as b6.
  pose proof (read _ _ sourceX10_law (xs _ (select10_law 1574%N eq_refl))) as b10.
  pose proof (read _ _ sourceX11_law (xs _ (select11_law 1574%N eq_refl))) as b11.
  pose proof (box46_law p d pos b2 b3 b6 b10 b11) as f.
  exact (conj f (east3_law p d pos f b2 b3 b11)).
Qed.

Theorem win47_law : Wins 710%N.
Proof.
  apply (ready_law 710%N _ _ _ _ (select2_law 710%N eq_refl) (select3_law 710%N eq_refl) (select7_law 710%N eq_refl) (select8_law 710%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX2_law (xs _ (select2_law 710%N eq_refl))) as b2.
  pose proof (read _ _ sourceX3_law (xs _ (select3_law 710%N eq_refl))) as b3.
  pose proof (read _ _ sourceX7_law (xs _ (select7_law 710%N eq_refl))) as b7.
  pose proof (read _ _ sourceX8_law (xs _ (select8_law 710%N eq_refl))) as b8.
  pose proof (read _ _ sourceX10_law (xs _ (select10_law 710%N eq_refl))) as b10.
  pose proof (box47_law p d pos b2 b3 b7 b8 b10) as f.
  exact (conj f (east7_law p d pos f b2 b3 b8)).
Qed.

Theorem win48_law : Wins 1222%N.
Proof.
  apply (ready_law 1222%N _ _ _ _ (select2_law 1222%N eq_refl) (select3_law 1222%N eq_refl) (select7_law 1222%N eq_refl) (select8_law 1222%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX2_law (xs _ (select2_law 1222%N eq_refl))) as b2.
  pose proof (read _ _ sourceX3_law (xs _ (select3_law 1222%N eq_refl))) as b3.
  pose proof (read _ _ sourceX7_law (xs _ (select7_law 1222%N eq_refl))) as b7.
  pose proof (read _ _ sourceX8_law (xs _ (select8_law 1222%N eq_refl))) as b8.
  pose proof (read _ _ sourceX11_law (xs _ (select11_law 1222%N eq_refl))) as b11.
  pose proof (box48_law p d pos b2 b3 b7 b8 b11) as f.
  exact (conj f (east3_law p d pos f b2 b3 b11)).
Qed.

Theorem win49_law : Wins 1350%N.
Proof.
  apply (ready_law 1350%N _ _ _ _ (select2_law 1350%N eq_refl) (select3_law 1350%N eq_refl) (select7_law 1350%N eq_refl) (select9_law 1350%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX2_law (xs _ (select2_law 1350%N eq_refl))) as b2.
  pose proof (read _ _ sourceX3_law (xs _ (select3_law 1350%N eq_refl))) as b3.
  pose proof (read _ _ sourceX7_law (xs _ (select7_law 1350%N eq_refl))) as b7.
  pose proof (read _ _ sourceX9_law (xs _ (select9_law 1350%N eq_refl))) as b9.
  pose proof (read _ _ sourceX11_law (xs _ (select11_law 1350%N eq_refl))) as b11.
  pose proof (box49_law p d pos b2 b3 b7 b9 b11) as f.
  exact (conj f (east3_law p d pos f b2 b3 b11)).
Qed.

Theorem win50_law : Wins 1606%N.
Proof.
  apply (ready_law 1606%N _ _ _ _ (select2_law 1606%N eq_refl) (select3_law 1606%N eq_refl) (select7_law 1606%N eq_refl) (select10_law 1606%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX2_law (xs _ (select2_law 1606%N eq_refl))) as b2.
  pose proof (read _ _ sourceX3_law (xs _ (select3_law 1606%N eq_refl))) as b3.
  pose proof (read _ _ sourceX7_law (xs _ (select7_law 1606%N eq_refl))) as b7.
  pose proof (read _ _ sourceX10_law (xs _ (select10_law 1606%N eq_refl))) as b10.
  pose proof (read _ _ sourceX11_law (xs _ (select11_law 1606%N eq_refl))) as b11.
  pose proof (box50_law p d pos b2 b3 b7 b10 b11) as f.
  exact (conj f (east3_law p d pos f b2 b3 b11)).
Qed.

Theorem win51_law : Wins 1226%N.
Proof.
  apply (ready_law 1226%N _ _ _ _ (select2_law 1226%N eq_refl) (select4_law 1226%N eq_refl) (select7_law 1226%N eq_refl) (select8_law 1226%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX2_law (xs _ (select2_law 1226%N eq_refl))) as b2.
  pose proof (read _ _ sourceX4_law (xs _ (select4_law 1226%N eq_refl))) as b4.
  pose proof (read _ _ sourceX7_law (xs _ (select7_law 1226%N eq_refl))) as b7.
  pose proof (read _ _ sourceX8_law (xs _ (select8_law 1226%N eq_refl))) as b8.
  pose proof (read _ _ sourceX11_law (xs _ (select11_law 1226%N eq_refl))) as b11.
  pose proof (box51_law p d pos b2 b4 b7 b8 b11) as f.
  exact (conj f (east8_law p d pos f b2 b4 b7)).
Qed.

Theorem win52_law : Wins 1610%N.
Proof.
  apply (ready_law 1610%N _ _ _ _ (select2_law 1610%N eq_refl) (select4_law 1610%N eq_refl) (select7_law 1610%N eq_refl) (select10_law 1610%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  intros p d ok rise xs.
  assert (pos:0<qa d) by (pose proof (ok 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  pose proof (ExactCell.read_law originX p d (proj1 (proj2 parent_law)) ok rise) as read.
  pose proof (read _ _ sourceX2_law (xs _ (select2_law 1610%N eq_refl))) as b2.
  pose proof (read _ _ sourceX4_law (xs _ (select4_law 1610%N eq_refl))) as b4.
  pose proof (read _ _ sourceX7_law (xs _ (select7_law 1610%N eq_refl))) as b7.
  pose proof (read _ _ sourceX10_law (xs _ (select10_law 1610%N eq_refl))) as b10.
  pose proof (read _ _ sourceX11_law (xs _ (select11_law 1610%N eq_refl))) as b11.
  pose proof (box52_law p d pos b2 b4 b7 b10 b11) as f.
  exact (conj f (east8_law p d pos f b2 b4 b7)).
Qed.

Theorem winners_law (m:N) (mem:In m winners) : Wins m.
Proof.
  unfold winners in mem. cbn [In] in mem.
  destruct mem as [h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|z]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]];try contradiction;subst m.
  - exact win1_law.
  - exact win2_law.
  - exact win3_law.
  - exact win4_law.
  - exact win5_law.
  - exact win6_law.
  - exact win7_law.
  - exact win8_law.
  - exact win9_law.
  - exact win10_law.
  - exact win11_law.
  - exact win12_law.
  - exact win13_law.
  - exact win14_law.
  - exact win15_law.
  - exact win16_law.
  - exact win17_law.
  - exact win18_law.
  - exact win19_law.
  - exact win20_law.
  - exact win21_law.
  - exact win22_law.
  - exact win23_law.
  - exact win24_law.
  - exact win25_law.
  - exact win26_law.
  - exact win27_law.
  - exact win28_law.
  - exact win29_law.
  - exact win30_law.
  - exact win31_law.
  - exact win32_law.
  - exact win33_law.
  - exact win34_law.
  - exact win35_law.
  - exact win36_law.
  - exact win37_law.
  - exact win38_law.
  - exact win39_law.
  - exact win40_law.
  - exact win41_law.
  - exact win42_law.
  - exact win43_law.
  - exact win44_law.
  - exact win45_law.
  - exact win46_law.
  - exact win47_law.
  - exact win48_law.
  - exact win49_law.
  - exact win50_law.
  - exact win51_law.
  - exact win52_law.
Qed.
