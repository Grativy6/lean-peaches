From Stdlib Require Import ZArith Reals Lra Lia Classical_Prop.
Require Import ClockAlgebra ClockRank Crossings FourSigns ImageForm ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable TileChoice SwapY FourRivals.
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

Local Abbreviation line := (ThreeKnots.line R Rplus Rmult).



Theorem all_law (n:nat) (X Y:K->Prop) (p q d:Q) (all:AllEvents n p q d) :
    RecordX n X p d /\ RecordY n Y q d.
Proof.
  destruct all as [[a [b [c [e [f [g [h j]]]]]]] [i [k [l [s [t [u v]]]]]]].
  split.
  - intros w [z input]. destruct z as [o|[o|[o|[o|[o|[o|[o|[o|[o|[o|o]]]]]]]]]];rewrite o;assumption.
  - unfold RecordY. repeat split;intros;assumption.
Qed.

Theorem places_law (n:nat) (X Y:K->Prop) (got:Decides n X Y) : (8<=n)%nat.
Proof.
  apply (proj1 (proj2 (ClockFaces.minimal_law n))).
  intros p q d ok all. destruct (all_law n X Y p q d all) as [i j].
  exact (got p q d ok i j).
Qed.

Theorem horizontal_law (n:nat) (X Y:K->Prop) (got:Decides n X Y) : Three X.
Proof.
  apply sorted_law. intros a b ua ub lt.
  destruct (all_law n (fun _=>True) Y _ _ _ (complete_law n)) as [xs ys].
  destruct (instant_law _ _ _ _ _ (xs a (conj ua I))) as [s [sl [sh sw]]].
  destruct (instant_law _ _ _ _ _ (xs b (conj ub I))) as [t [tl [th tw]]].
  pose proof (order_law _ (proj1 (proj2 parent_law)) _ _ tl sh (ltac:(lra))) as g.
  set (z:=fun i:nat=>match i with O=>s|_=>t end).
  assert (ts:Times 2 z).
  { split.
    - intros i _. destruct i;cbn [z];split;assumption.
    - intros i j h k. assert (i=0%nat) by lia. assert (j=1%nat) by lia. subst i j. exact g. }
  destruct (straight_law _ _ ts (ltac:(lia)) _ _ (proj1 (proj2 parent_law)) (proj2 (proj2 parent_law))) as [r [v [f h]]].
  pose proof (PickEvents.exact_law n _ _ _ _ _ base_law ts h) as y.
  assert (u:Agrees n originX (line originY base r v) base a)
    by (rewrite <-sw;exact (y 0%nat (ltac:(lia)))).
  assert (w:Agrees n originX (line originY base r v) base b)
    by (rewrite <-tw;exact (y 1%nat (ltac:(lia)))).
  apply NNPP. intros bad.
  assert (record:RecordX n X (line originY base r v) base).
  { intros m use. destruct (Req_dec m a) as [ma|ma]. rewrite ma. exact u.
    destruct (Req_dec m b) as [mb|mb]. rewrite mb. exact w.
    exfalso. apply bad. exists m. tauto. }
  pose proof (proj2 (got _ _ _ (conj base_law (conj f (proj2 (proj2 parent_law)))) record ys)) as z0.
  rewrite outline_law,(ThreeKnots.row_law R 0 1 Rplus Rmult Rminus Ropp RTheory) in z0. lra.
Qed.

Theorem vertical_law (n:nat) (k:(n<=11)%nat) (X Y:K->Prop) (got:Decides n X Y) : EveryY Y.
Proof.
  pose proof (places_law n X Y got) as h.
  assert (x:RecordX n X altX altD) by (intros w g;exact (altXMatches_law n h k w (proj1 g))).
  assert (reject:forall q:Q, Allowed altX q altD /\ Oval altX q altD -> RecordY n Y q altD -> False).
  { intros q [a [_ z]] m. pose proof (proj2 (got _ _ _ a x m)). lra. }
  unfold EveryY. repeat split;apply NNPP;intros j.
  - destruct (omit9Matches_law n h k) as [a [b c]]. apply (reject _ omit9_law). unfold RecordY. tauto.
  - destruct (omit11Matches_law n h k) as [a [b c]]. apply (reject _ omit11_law). unfold RecordY. tauto.
  - destruct (omit13Matches_law n h k) as [a [b c]]. apply (reject _ omit13_law). unfold RecordY. tauto.
  - destruct (omit15Matches_law n h k) as [a [b c]]. apply (reject _ omit15_law). unfold RecordY. tauto.
Qed.

Theorem classify_law (n:nat) (k:(n<=11)%nat) (X Y:K->Prop) :
    Decides n X Y <-> (8<=n)%nat /\ Three X /\ EveryY Y.
Proof.
  split.
  - intros h. exact (conj (places_law _ _ _ h) (conj (horizontal_law _ _ _ h) (vertical_law _ k _ _ h))).
  - intros [h [a b]]. exact (enough_law n h X Y a b).
Qed.
