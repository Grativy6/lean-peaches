From Stdlib Require Import ZArith Reals Lra Lia Classical_Prop List PeanoNat.
Require Import ClockAlgebra ClockRank Crossings ImageForm FourSigns ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable SwapY FourRivals TileChoice AllFour Bump FineWindows OneAway Survival FineRates NewClock FourKnots FourByThree OneFaded .
Import ListNotations.
Open Scope R_scope.
Local Abbreviation K := R.
Local Abbreviation Q := (Quad R).
Local Abbreviation val := (ClockAlgebra.val R Rplus Rmult).

Definition HasY (n:nat) (z:K) := Agrees n originY originY base z.

Theorem original_law (n:nat) : HasY n 9 /\ HasY n 11 /\ HasY n 13 /\ HasY n 15.
Proof.
  destruct (AllFour.all_law n (fun _=>True) (fun _=>True) _ _ _ (complete_law n)) as [_ [a [b [c d]]]].
  exact (conj (a I) (conj (b I) (conj (c I) (d I)))).
Qed.

Theorem short_law (n:nat) (X Y:K->Prop) (ok:Decides n X Y) (u v z:K)
    (t0:HasY n u) (t1:HasY n v) (t2:HasY n z) (uv:u<v) (vz:v<z)
    (few:forall k, YWall k -> Y k -> k=u \/ k=v \/ k=z) : NeedFive X.
Proof.
  intros A B C E aw bw cw ew ab bc ce cover.
  destruct (AllFour.all_law n (fun _=>True) (fun _=>True) _ _ _ (complete_law n)) as [xs _].
  destruct (instant_law _ _ _ _ _ (xs A (conj aw I))) as [a [al [ah av]]].
  destruct (instant_law _ _ _ _ _ (xs B (conj bw I))) as [b [bl [bh bv]]].
  destruct (instant_law _ _ _ _ _ (xs C (conj cw I))) as [c [cl [ch cv]]].
  destruct (instant_law _ _ _ _ _ (xs E (conj ew I))) as [e [el [eh ev]]].
  destruct (instant_law _ _ _ _ _ t0) as [r [rl [rh rv]]].
  destruct (instant_law _ _ _ _ _ t1) as [s [sl [sh sv]]].
  destruct (instant_law _ _ _ _ _ t2) as [t [tl [th tv]]].
  destruct parent_law as [_ [xp yp]].
  pose proof (order_law _ xp _ _ bl ah (ltac:(lra))) as f.
  pose proof (order_law _ xp _ _ cl bh (ltac:(lra))) as f1.
  pose proof (order_law _ xp _ _ el ch (ltac:(lra))) as f2.
  pose proof (order_law _ yp _ _ sl rh (ltac:(lra))) as f3.
  pose proof (order_law _ yp _ _ tl sh (ltac:(lra))) as f4.
  destruct (scene_law n _ _ _ _ _ _ _ al f f1 f2 eh rl f3 f4 th) as [p [q [d [w [bad [i j]]]]]].
  apply bad. apply (ok p q d w).
  - intros z0 m. destruct (cover _ m) as [o|[o|[o|o]]].
    + rewrite o,<-av. apply i;tauto.
    + rewrite o,<-bv. apply i;tauto.
    + rewrite o,<-cv. apply i;tauto.
    + rewrite o,<-ev. apply i;tauto.
  - assert (same : forall k, YWall k -> Y k -> Agrees n originY q d k).
    { intros k d0 y0. destruct (few k d0 y0) as [h|[h|h]].
      - rewrite h,<-rv. apply j;tauto.
      - rewrite h,<-sv. apply j;tauto.
      - rewrite h,<-tv. apply j;tauto. }
    unfold RecordY. repeat split;apply same;unfold YWall;auto.
Qed.

Theorem missing_law (n:nat) (X Y:K->Prop) (ok:Decides n X Y) (miss:~EveryY Y) : NeedFive X.
Proof.
 destruct (original_law n) as [a [b [c d]]].
 destruct (classic (Y 9)) as [h9|h9].
  2:{ apply (short_law n X Y ok _ _ _ b c d (ltac:(lra)) (ltac:(lra))).
      intros v0 f g. destruct f as [h|[h|[h|h]]];subst;tauto. }
 destruct (classic (Y 11)) as [h11|h11].
  2:{ apply (short_law n X Y ok _ _ _ a c d (ltac:(lra)) (ltac:(lra))).
      intros v0 f g. destruct f as [h|[h|[h|h]]];subst;tauto. }
 destruct (classic (Y 13)) as [h13|h13].
  2:{ apply (short_law n X Y ok _ _ _ a b d (ltac:(lra)) (ltac:(lra))).
      intros v0 f g. destruct f as [h|[h|[h|h]]];subst;tauto. }
 destruct (classic (Y 15)) as [h15|h15].
  2:{ apply (short_law n X Y ok _ _ _ a b c (ltac:(lra)) (ltac:(lra))).
      intros v0 f g. destruct f as [h|[h|[h|h]]];subst;tauto. }
 exfalso. apply miss. unfold EveryY. tauto.
Qed.

Definition owns (xs:list K) (t:K) := In t xs.

Theorem width_law (xs:list K) (w:Three (owns xs)) : (3<=length xs)%nat.
Proof.
  destruct w as [a [b [c [[_ ha] [[_ hb] [[_ hc] [ab bc]]]]]]].
  assert (nd:NoDup [a;b;c]) by (repeat constructor;simpl;intuition lra).
  refine (NoDup_incl_length nd _).
  intros v m. destruct m as [e|[e|[e|[]]]];subst;assumption.
Qed.

Theorem extend_law (xs:list K) (w:Three (owns xs)) (enough:NeedFive (owns xs)) :
   (5<=length xs)%nat.
Proof.
  destruct w as [a [b [c [ha [hb [hc [ab bc]]]]]]].
  assert (expand:forall d:K,XWall d -> d<>a -> d<>b -> d<>c ->
     exists e,Use (owns xs) e /\ e<>a /\ e<>b /\ e<>c /\ e<>d).
  { intros d hd u v z. apply NNPP. intros bad.
    assert (cover:forall e,Use (owns xs) e -> e=a \/ e=b \/ e=c \/ e=d).
    { intros e h. apply NNPP. intros diff. apply bad. exists e;tauto. }
    pose proof (proj1 ha) as k. pose proof (proj1 hb) as l. pose proof (proj1 hc) as m.
    destruct (Rlt_dec d a).
    - apply (enough d a b c hd k l m (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
      intros e h. specialize (cover e h);tauto.
    - destruct (Rlt_dec d b).
      + apply (enough a d b c k hd l m (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
        intros e h. specialize (cover e h);tauto.
      + destruct (Rlt_dec d c).
        * apply (enough a b d c k l hd m (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
          intros e h. specialize (cover e h);tauto.
        * exact (enough a b c d k l m hd (ltac:(lra)) (ltac:(lra)) (ltac:(lra)) cover). }
  assert (spare:exists d, XWall d /\ d<>a /\ d<>b /\ d<>c).
  { apply NNPP. intro bad.
    assert (sub:incl [1;3;5;7] [a;b;c]).
    { intros x h. assert (k:XWall x) by (destruct h as [e|[e|[e|[e|[]]]]];subst;unfold XWall;tauto).
      apply NNPP. intro g. apply bad. exists x. simpl in g. intuition congruence. }
    assert (nd:NoDup [1;3;5;7]) by (repeat constructor;simpl;intuition lra).
    pose proof (NoDup_incl_length nd sub). simpl in H. lia. }
  destruct spare as [d0 [w0 [a0 [b0 c0]]]].
  destruct (expand _ w0 a0 b0 c0) as [d [hd [da [db [dc _]]]]].
  destruct (expand _ (proj1 hd) da db dc) as [e [he [ea [eb [ec ed]]]]].
  assert (nd:NoDup [e;d;a;b;c]) by (repeat constructor;simpl;intuition lra).
  refine (NoDup_incl_length nd _).
  intros v h. destruct h as [z|[z|[z|[z|[z|[]]]]]];subst;unfold Use,owns in *;tauto.
Qed.
