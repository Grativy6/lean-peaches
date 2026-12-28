From Stdlib Require Import ZArith Reals Lra Lia.
Require Import ClockAlgebra ClockRank Crossings FourSigns ImageForm ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable.
Open Scope R_scope.
Local Abbreviation K := R.
Local Abbreviation Q := (Quad R).
Local Abbreviation mkQ := (ClockAlgebra.mkQ R).
Local Abbreviation qa := (ClockAlgebra.qa R).
Local Abbreviation qb := (ClockAlgebra.qb R).
Local Abbreviation qc := (ClockAlgebra.qc R).
Local Abbreviation val := (ClockAlgebra.val R Rplus Rmult).
Local Abbreviation p1 := (ClockAlgebra.p1 R Rplus Rmult).
Local Abbreviation p2 := (ClockAlgebra.p2 R Rplus Rmult).
Local Abbreviation p3 := (ClockAlgebra.p3 R Rplus Rmult).
Local Abbreviation p4 := (ClockAlgebra.p4 R Rplus Rmult).
Local Abbreviation m0 := (ClockAlgebra.m0 R Rmult).
Local Abbreviation m1 := (ClockAlgebra.m1 R Rplus Rmult).
Local Abbreviation m2 := (ClockAlgebra.m2 R Rplus Rmult).
Local Abbreviation m3 := (ClockAlgebra.m3 R Rplus Rmult).
Local Abbreviation m4 := (ClockAlgebra.m4 R Rmult).
Local Abbreviation mix := (ClockAlgebra.mix R Rmult Rminus).

Local Abbreviation cast := IZR.

Local Abbreviation perp := (ImageForm.perp R Rmult Rminus).
Local Abbreviation volume := (ImageForm.volume R Rplus Rmult Rminus).
Local Abbreviation area := (ImageForm.area R Rplus Rmult Rminus).
Local Abbreviation pairing := (ImageForm.pairing R Rplus Rmult Rminus).
Local Abbreviation equation := (ImageForm.equation R Rplus Rmult Rminus).
Local Abbreviation fullDet := (ImageForm.fullDet R Rplus Rmult Rminus).
Local Abbreviation partDisc := (ImageForm.partDisc R Rplus Rmult Rminus).
Local Abbreviation slopeGap := (ImageForm.slopeGap R Rplus Rmult Rminus).

Local Abbreviation bow := (BowForm.bow R Rplus Rmult Rminus).
Local Abbreviation signed := (BowForm.signed R Rplus Rmult Rminus).
Local Abbreviation row3 := (BowForm.row3 R Rplus Rmult).
Local Abbreviation dist := (BowForm.dist R Rmult Rminus).



Definition Use (X:K->Prop) (w:K) := XWall w /\ X w.
Definition Three (X:K->Prop) :=
  exists a b c:K, Use X a /\ Use X b /\ Use X c /\ a+2<=b /\ b+2<=c.
Definition EveryY (Y:K->Prop) := Y 9 /\ Y 11 /\ Y 13 /\ Y 15.
Definition RecordX (n:nat) (X:K->Prop) (p d:Q) :=
  forall a:K, Use X a -> Agrees n originX p d a.
Definition RecordY (n:nat) (Y:K->Prop) (q d:Q) :=
  (Y 9 -> Agrees n originY q d 9) /\ (Y 11 -> Agrees n originY q d 11) /\
  (Y 13 -> Agrees n originY q d 13) /\ (Y 15 -> Agrees n originY q d 15).
Definition Decides (n:nat) (X Y:K->Prop) :=
  forall p q d:Q, Allowed p q d -> RecordX n X p d -> RecordY n Y q d -> Hyper p q d.

Theorem enough_law (n:nat) (g:(8<=n)%nat) (X Y:K->Prop)
    (tr:Three X) (all:EveryY Y) : Decides n X Y.
Proof.
  intros p q d ok rx ry. destruct tr as [a [b [c [k [l [m [u v]]]]]]].
  destruct guides_law as [_ [_ [_ [_ [z4 [z5 [z6 z7]]]]]]].
  destruct all as [h [i [j o]]]. destruct ry as [f [g1 [g2 g3]]].
  pose proof (proj2 (proj2 parent_law)) as rise. pose proof (proj1 ok) as leg. pose proof (proj2 (proj2 ok)) as inc.
  pose proof (box_law _ g _ _ _ rise leg inc _ _ _ _ _ z4 (f h)) as r.
  pose proof (box_law _ g _ _ _ rise leg inc _ _ _ _ _ z5 (g1 i)) as s.
  pose proof (box_law _ g _ _ _ rise leg inc _ _ _ _ _ z6 (g2 j)) as t.
  pose proof (box_law _ g _ _ _ rise leg inc _ _ _ _ _ z7 (g3 o)) as z.
  assert (test:forall w:K, Use X w -> Mark p q d w).
  { intros w j1. exact (pass_law _ g _ _ _ ok (conj r (conj s (conj t z))) w (proj1 j1) (rx _ j1)). }
  pose proof (Cap.shape_law _ _ _ ok a b c u v (test a k) (test b l) (test c m)) as e.
  assert (x:0<qa d) by (pose proof (leg 0 (ltac:(lra)) (ltac:(lra))) as pos;unfold ClockAlgebra.val in pos;lra).
  pose proof (FourY.positive_law d x (FourY.squeeze_law q d (proj1 r) (proj2 s) (proj1 t) (proj2 z))) as ar.
  split. exact (drawing_law _ _ _ leg e). rewrite outline_law. apply Rmult_lt_0_compat;[nra|exact ar].
Qed.

Theorem gap_law (a b:K) (e:XWall a) (f:XWall b) (h:a<b) : a+2<=b.
Proof.
  destruct e as [e|[e|[e|[e|[e|[e|[e|[e|[e|[e|e]]]]]]]]]],f as [f|[f|[f|[f|[f|[f|[f|[f|[f|[f|f]]]]]]]]]];subst a;subst b;lra.
Qed.

Definition Beyond (X:K->Prop) :=
  forall a b:K, XWall a -> XWall b -> a<b -> exists c:K, Use X c /\ c<>a /\ c<>b.

Theorem sorted_law (X:K->Prop) (h:Beyond X) : Three X.
Proof.
  assert (ord:forall a b:K, Use X a -> Use X b -> a<b -> Three X).
  { intros a b u v lt. destruct (h a b (proj1 u) (proj1 v) lt) as [c [x [y z]]].
    pose proof (gap_law a b (proj1 u) (proj1 v) lt) as gap.
    destruct (Rlt_dec c a) as [ca|ac].
    - exists c,a,b. exact (conj x (conj u (conj v (conj (gap_law _ _ (proj1 x) (proj1 u) ca) gap)))).
    - destruct (Rlt_dec c b) as [cb|bc].
      + exists a,c,b. exact (conj u (conj x (conj v (conj (gap_law _ _ (proj1 u) (proj1 x) (ltac:(lra)))
            (gap_law _ _ (proj1 x) (proj1 v) cb))))).
      + exists a,b,c. exact (conj u (conj v (conj x (conj gap (gap_law _ _ (proj1 v) (proj1 x) (ltac:(lra))))))). }
  destruct (h 1 3 (or_introl eq_refl) (or_intror (or_introl eq_refl)) (ltac:(lra))) as [a [u [j _]]].
  assert (l:1<a).
  { pose proof (proj1 u) as w. destruct w as [e|[e|[e|[e|[e|[e|[e|[e|[e|[e|e]]]]]]]]]];lra. }
  destruct (h 1 a (or_introl eq_refl) (proj1 u) l) as [b [v [_ k]]].
  destruct (Rlt_dec b a) as [ba|ab]. exact (ord b a v u ba). apply (ord a b u v);lra.
Qed.
