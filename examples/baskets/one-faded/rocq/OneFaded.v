From Stdlib Require Import ZArith Reals Lra Lia Classical_Prop.
Require Import ClockAlgebra ClockRank Crossings FourSigns ImageForm ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable TileChoice SwapY FourRivals AllFour FineWindows OneAway Bump FineRates NewClock FourKnots Survival FourByThree.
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

Local Abbreviation line := (ThreeKnots.line R Rplus Rmult).
Local Abbreviation step := (ThreeKnots.step R Rplus Rmult).
Local Abbreviation turn := (ThreeKnots.turn R Rplus Rmult Rminus).

Local Abbreviation shift := (Bump.shift R Rplus Rmult Rminus).
Local Abbreviation lifted := (Bump.lifted R Rplus Rmult Rminus).
Local Abbreviation swingTerm := (Bump.swingTerm R Rplus Rmult Rminus).



Theorem miss_law (n:nat) (X Y:K->Prop) (a b:K) (le:a<b)
    (existsA:Agrees n originY originY base a) (existsB:Agrees n originY originY base b)
    (small:forall c,YWall c->Y c->c=a \/ c=b) : ~Decides n X Y.
Proof.
  intros got.
  destruct (instant_law _ _ _ _ _ existsA) as [s [sl [sh sw]]].
  destruct (instant_law _ _ _ _ _ existsB) as [t [tl [th tw]]].
  pose proof (order_law _ (proj2 (proj2 parent_law)) _ _ tl sh (ltac:(lra))) as g.
  set (z:=fun i:nat=>match i with O=>s|_=>t end).
  assert (ts:Times 2 z).
  { split.
    - intros i _. destruct i;cbn [z];split;assumption.
    - intros i j h k. assert (i=0%nat) by lia. assert (j=1%nat) by lia. subst i j. exact g. }
  destruct (straight_law _ _ ts (ltac:(lia)) _ _ (proj2 (proj2 parent_law)) (proj1 (proj2 parent_law))) as [r [v [f h]]].
  pose proof (PickEvents.exact_law n _ _ _ _ _ base_law ts h) as y.
  set (q:=line originX base r v).
  assert (proof:forall c:K,YWall c->Y c->Agrees n originY q base c).
  { intros c u k. destruct (small c u k) as [j|j].
    - rewrite j,<-sw. exact (y 0%nat (ltac:(lia))).
    - rewrite j,<-tw. exact (y 1%nat (ltac:(lia))). }
  pose proof (proj1 (AllFour.all_law n X Y _ _ _ (complete_law n))) as xs.
  assert (pair:RecordY n Y q base).
  { unfold RecordY. repeat apply conj;apply proof;unfold YWall;auto. }
  pose proof (proj2 (got _ _ _ (conj base_law (conj (proj1 (proj2 parent_law)) f)) xs pair)) as j.
  rewrite outline_law,(ThreeKnots.column_law R 0 1 Rplus Rmult Rminus Ropp RTheory) in j. lra.
Qed.

Theorem limit_law (n:nat) (X Y:K->Prop) (got:Decides n X Y) :
    (Y 9 \/ Y 11) /\ (Y 13 \/ Y 15).
Proof.
  destruct (AllFour.all_law n X (fun _=>True) _ _ _ (complete_law n)) as [_ [i [j [k l]]]].
  split;apply NNPP;intros a.
  - refine (miss_law n X Y 13 15 (ltac:(lra)) (k I) (l I) _ got).
    intros c [u|[u|[u|u]]] item;subst c;first [tauto|left;reflexivity|right;reflexivity].
  - refine (miss_law n X Y 9 11 (ltac:(lra)) (i I) (j I) _ got).
    intros c [u|[u|[u|u]]] item;subst c;first [tauto|left;reflexivity|right;reflexivity].
Qed.

Theorem vertical_law (n:nat) (X Y:K->Prop) (ok:Safe n X Y) : EveryY Y.
Proof.
  pose proof (proj1 (limit_law _ _ _ (proj2 ok 11))) as a.
  pose proof (proj1 (limit_law _ _ _ (proj2 ok 9))) as b.
  pose proof (proj2 (limit_law _ _ _ (proj2 ok 15))) as c.
  pose proof (proj2 (limit_law _ _ _ (proj2 ok 13))) as d.
  unfold cut in a,b,c,d. unfold EveryY. repeat apply conj.
  - destruct a as [[e _]|[_ e]]. exact e. exfalso. apply e. reflexivity.
  - destruct b as [[_ e]|[e _]]. exfalso. apply e. reflexivity. exact e.
  - destruct c as [[e _]|[_ e]]. exact e. exfalso. apply e. reflexivity.
  - destruct d as [[_ e]|[e _]]. exfalso. apply e. reflexivity. exact e.
Qed.

Theorem two_law (n:nat) (X Y:K->Prop) : ~Decides n X (cut (cut Y 9) 11).
Proof.
  intros z. destruct (proj1 (limit_law _ _ _ z)) as [h|h].
  - exact (proj2 (proj1 h) eq_refl).
  - exact (proj2 h eq_refl).
Qed.

Theorem minimum_law (n:nat) :
    (Safe n FiveX Survival.FourY <-> (12<=n)%nat) /\
    (forall X Y, Safe n X Y -> (12<=n)%nat /\ NeedFive X /\ EveryY Y) /\
    forall X Y, ~Decides n X (cut (cut Y 9) 11).
Proof.
  split. exact (nine_law n). split.
  - intros X Y h. exact (conj (price_law _ _ _ h)
      (conj (FourByThree.horizontal_law _ _ _ h) (OneFaded.vertical_law _ _ _ h))).
  - exact (two_law n).
Qed.
