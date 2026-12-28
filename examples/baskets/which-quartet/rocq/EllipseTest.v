From Stdlib Require Import ZArith Reals Lra Lia NArith List Bool.
Require Import ClockAlgebra ClockRank Crossings ImageForm FourSigns ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable SwapY FourRivals TileChoice AllFour FineWindows OneAway Survival ExactCell FarSide Landmarks Layouts FieldTest.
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

Definition z0 (p d : Q) :=
  qb p*qa d-qa p*qb d.

Definition z1 (p d : Q) :=
  qc p*qa d-qa p*qc d.

Definition z2 (p d : Q) :=
  qc p*qb d-qb p*qc d.

Definition Climb (p d:Q) := z1 p d<0 /\ 0<z2 p d /\ 0<z0 p d+2*z1 p d.

Definition GoodOval (p q d:Q) :=
  0<qa d+qb d /\ qb d<0 /\ 0<qc d /\ Climb p d /\ Climb q d /\
  volume p q d<>0 /\ area d<0.

Theorem climb_law (p d:Q) (h:Climb p d) : Rising p d.
Proof.
  destruct h as [a [b c]]. apply rise_law. intros s t l u r.
  assert (g:0<=z2 p d*(s*t)) by (apply Rmult_le_pos;[lra|nra]).
  assert (j:z1 p d*2<=z1 p d*(s+t)) by nra.
  change (0<z0 p d+z1 p d*(s+t)+z2 p d*s*t). lra.
Qed.

Theorem ellipse_law (p q d:Q) (h:GoodOval p q d) : Allowed p q d /\ Oval p q d.
Proof.
  destruct h as [a [b [c [e [f [t u]]]]]].
  assert (ok:Legal d).
  { intros s i j. unfold ClockAlgebra.val.
    assert (x:0<=qc d*(s*s)) by (apply Rmult_le_pos;[lra|nra]). nra. }
  split. exact (conj ok (conj (climb_law _ _ e) (climb_law _ _ f))).
  split. exact (drawing_law _ _ _ ok t).
  rewrite outline_law. assert (0<volume p q d*volume p q d) by nra. nra.
Qed.

Theorem rival_law (m:N) (p q d:Q) (ok:GoodOval p q d)
    (ys:Across q d 9 156350375109 /\ Across q d 11 377639585578 /\ Across q d 13 598916371742)
    (xs:RecordX 12 (Pick m) p d) : Defeat m.
Proof.
  destruct (EllipseTest.ellipse_law p q d ok) as [a b].
  destruct ys as [l [r k]].
  exists p,q,d. refine (conj a (conj b (conj xs _))).
  unfold RecordY. repeat apply conj.
  - intros _. exact (mimic_law _ _ _ _ _ sourceY1_law l).
  - intros _. exact (mimic_law _ _ _ _ _ sourceY2_law r).
  - intros _. exact (mimic_law _ _ _ _ _ sourceY3_law k).
  - intros [_ z]. exfalso. exact (z eq_refl).
Qed.
