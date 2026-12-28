From Stdlib Require Import ZArith Reals Lra Lia.
Require Import ClockAlgebra ClockRank Crossings FourSigns ImageForm ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable TileChoice SwapY FourRivals AllFour FineWindows OneAway Bump FineRates NewClock FourKnots Survival.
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



Theorem stamp_law (n:nat) (p d u:Q) (w t:K) (leg:Legal d) (x:0<=t) (y:t<=1)
    (read:wave 10 u base t=w) (matchAt:val p t=val d t*ratio u base t) :
    Agrees n u p d w.
Proof.
  pose proof (leg t x y).
  assert (eq:ratio p d t=ratio u base t) by (unfold ratio at 1;rewrite matchAt;field;lra).
  assert (times:Times 1 (fun _=>t)).
  { split. intros _ _. exact (conj x y). intros i j s g. lia. }
  rewrite <-read.
  exact (PickEvents.exact_law n 1 _ u p d leg times (fun _ _=>eq) 0%nat (ltac:(lia))).
Qed.

Theorem scene_law (n:nat) (a b c e r s t:K)
    (w:0<=a) (x:a<b) (y:b<c) (z:c<e) (v:e<=1)
    (u:0<=r) (j:r<s) (k:s<t) (g:t<=1) :
    exists p q d:Q, Allowed p q d /\ ~Hyper p q d /\
    (forall i,i=a \/ i=b \/ i=c \/ i=e -> Agrees n originX p d (wave 10 originX base i)) /\
    (forall i,i=r \/ i=s \/ i=t -> Agrees n originY q d (wave 10 originY base i)).
Proof.
  set (d:=newD a b c e).
  destruct (NewClock.shape_law a b c e w x y z v) as [lit disc].
  set (p:=follow originX d a b c). set (q:=follow originY d r s t).
  pose proof (legal_law d lit) as h.
  pose proof (follow_law originX d lit a b c w x y (ltac:(lra)) (or_introl eq_refl)) as inc.
  pose proof (follow_law originY d lit r s t u j k g (or_intror eq_refl)) as incy.
  exists p,q,d. split. exact (conj h (conj inc incy)).
  split.
  - intros [_ bad]. rewrite outline_law in bad. change (area d<0) in disc.
    pose proof (Rle_0_sqr (volume p q d)) as sign. unfold Rsqr in sign.
    clear -sign disc bad. nra.
  - split.
    + destruct (matches_law originX d a b c w x y (ltac:(lra))) as [h1 [h2 h3]].
      pose proof (through_law _ _ _ _ w x y z v) as h4.
      intros i [g1|[g1|[g1|g1]]];apply (stamp_law n _ _ _ _ i h);subst i;first [reflexivity|assumption|lra].
    + destruct (matches_law originY d r s t u j k g) as [h1 [h2 h3]].
      intros i [g1|[g1|g1]];apply (stamp_law n _ _ _ _ i h);subst i;first [reflexivity|assumption|lra].
Qed.

Definition NeedFive (X:K->Prop) :=
  forall a b c e:K, XWall a -> XWall b -> XWall c -> XWall e -> a<b -> b<c -> c<e ->
    ~(forall w, Use X w -> w=a \/ w=b \/ w=c \/ w=e).

Theorem horizontal_law (n:nat) (X Y:K->Prop) (ok:Safe n X Y) : NeedFive X.
Proof.
  intros A B C E aw bw cw ew ab bc ce cover.
  destruct (AllFour.all_law n (fun _=>True) (fun _=>True) _ _ _ (complete_law n)) as [xs ys].
  destruct (instant_law _ _ _ _ _ (xs A (conj aw I))) as [a [al [ah av]]].
  destruct (instant_law _ _ _ _ _ (xs B (conj bw I))) as [b [bl [bh bv]]].
  destruct (instant_law _ _ _ _ _ (xs C (conj cw I))) as [c [cl [ch cv]]].
  destruct (instant_law _ _ _ _ _ (xs E (conj ew I))) as [e [el [eh ev]]].
  destruct (instant_law _ _ _ _ _ (proj1 ys I)) as [r [rl [rh rv]]].
  destruct (instant_law _ _ _ _ _ (proj1 (proj2 ys) I)) as [s [sl [sh sv]]].
  destruct (instant_law _ _ _ _ _ (proj1 (proj2 (proj2 ys)) I)) as [t [tl [th tv]]].
  destruct parent_law as [_ [xp yp]].
  pose proof (order_law _ xp _ _ bl ah (ltac:(lra))) as f.
  pose proof (order_law _ xp _ _ cl bh (ltac:(lra))) as f1.
  pose proof (order_law _ xp _ _ el ch (ltac:(lra))) as f2.
  pose proof (order_law _ yp _ _ sl rh (ltac:(lra))) as f3.
  pose proof (order_law _ yp _ _ tl sh (ltac:(lra))) as f4.
  destruct (scene_law n _ _ _ _ _ _ _ al f f1 f2 eh rl f3 f4 th) as [p [q [d [w [bad [i j]]]]]].
  apply bad. apply (proj2 ok 15 p q d w).
  - intros z m. destruct (cover _ m) as [o|[o|[o|o]]].
    + rewrite o,<-av. apply i;tauto.
    + rewrite o,<-bv. apply i;tauto.
    + rewrite o,<-cv. apply i;tauto.
    + rewrite o,<-ev. apply i;tauto.
  - unfold RecordY,cut. repeat split.
    + intros _. rewrite <-rv. apply j;tauto.
    + intros _. rewrite <-sv. apply j;tauto.
    + intros _. rewrite <-tv. apply j;tauto.
    + intros [_ no]. exfalso. apply no. reflexivity.
Qed.
