From Stdlib Require Import Arith PeanoNat ZArith Lia Bool Ring List.
Require Import PolynomialRows SplitRows ThreeCorners Segment ScaledRows WordScale
               MixedTail SmallWeights RawPrefix ReadingLayer.
Require WordLifts FlatRoster.
Import ListNotations.
Open Scope Z_scope.
Require Import HeadDegree.

(* The centre and the displaced right child have the same height at
   the pole 138, although their precisions differ by one. *)
Definition site w a d := (8<=w /\ w<=d<=S w /\ height (a-138) d=w)%nat.

Lemma self_height d : height 0 d=d.
Proof.
  pose proof (bounded_price d 0 d ltac:(lia) (Z.divide_0_r _)).
  pose proof (low_height 0 d);lia.
Qed.
Lemma ordinary w (lo:(8<=w)%nat) : site w 138 w.
Proof. unfold site. rewrite Z.sub_diag,self_height;lia. Qed.
Lemma displaced w (lo:(8<=w)%nat) : site w (138+bits w) (S w).
Proof.
  unfold site. replace (138+bits w-138) with (bits w) by ring.
  split;[lia|split;[lia|]].
  apply exact_height;[split;[apply Z.divide_refl|apply no_bit]|lia].
Qed.

Lemma known w a d (loc:site w a d) : (bits w|a-138).
Proof. destruct loc as [_ [_ e]]. rewrite <-e. apply low_cost. Qed.
Lemma same_low a w d i (loc:site w a d) (small:(i<=145)%nat) (ne:i<>138%nat) :
    height (a-Z.of_nat i) d=height (138-Z.of_nat i) 8.
Proof.
  pose proof (known _ _ _ loc). destruct loc as [u [v _]].
  assert (x:-bits 8<138-Z.of_nat i<bits 8).
  { change (bits 8) with 256;lia. }
  destruct (small_height _ _ x ltac:(lia)) as [l odd].
  pose proof (sure _ _ odd) as [yes no].
  set (p:=height (138-Z.of_nat i) 8) in *.
  apply exact_height;[split|lia].
  - replace (a-Z.of_nat i) with (a-138+(138-Z.of_nat i)) by ring.
    apply Z.divide_add_r; [eapply lower;[|exact H];lia|auto].
  - intro bad. apply no.
    replace (138-Z.of_nat i) with (a-Z.of_nat i-(a-138)) by ring.
    apply Z.divide_sub_r;[assumption|eapply lower;[|exact H];lia].
Qed.

Lemma partial w a d i (loc:site w a d) (lo:(i<=146)%nat) :
    (fee a d i+8=fee 138 8 i+if 138<?i then w else 8)%nat.
Proof.
  induction i as [|i ih];[reflexivity|].
  specialize (ih ltac:(lia)). cbn [fee].
  destruct (Nat.eq_dec i 138) as [->|ne].
  - change (Z.of_nat 138) with 138.
    rewrite (proj2 (proj2 loc)),Z.sub_diag,self_height.
    rewrite Nat.ltb_irrefl in ih. rewrite (proj2 (Nat.ltb_lt 138 139) ltac:(lia)). lia.
  - rewrite (same_low a w d i loc ltac:(lia) ne).
    destruct (Nat.ltb_spec 138 i),(Nat.ltb_spec 138 (S i));lia.
Qed.
Lemma first_fee w a d (loc:site w a d) : fee a d 146=(139+w)%nat.
Proof.
  pose proof (partial _ _ _ 146 loc ltac:(lia)) as q.
  assert (fee 138 8 146=147%nat) by (vm_compute;reflexivity).
  rewrite H in q. change (138<?146)%nat with true in q. lia.
Qed.

Lemma small_tag w a d (loc:site w a d) : samples a d 145=tag a d 138.
Proof.
  assert (never:forall i,(i<=145)%nat->i<>138%nat->tag a d i=O).
  { intros i u ne. unfold tag. rewrite (same_low a w d i loc u ne).
    pose proof (low_height (138-Z.of_nat i) 8).
    destruct loc as [hi [[sm _] _]]. destruct (Nat.eqb_spec (height (138-Z.of_nat i) 8) d);[|reflexivity].
    destruct (small_height (138-Z.of_nat i) 8 ltac:(change (bits 8) with 256;lia) ltac:(lia)). lia. }
  assert (eq:forall i,(i<=145)%nat->samples a d i=if (138<=?i)%nat then tag a d 138 else O).
  { induction i as [|i ih];intro hi;[apply never;lia|].
    cbn [samples]. rewrite ih by lia.
    destruct (Nat.eq_dec (S i) 138) as [p|p].
    - rewrite p. destruct (Nat.leb_spec 138 i);[lia|]. rewrite Nat.add_0_r;reflexivity.
    - rewrite never by lia. destruct (Nat.leb_spec 138 i),(Nat.leb_spec 138 (S i));lia. }
  apply eq;lia.
Qed.

Lemma ord_above t : Z.of_nat t<bits t.
Proof.
  unfold bits. apply Z.pow_gt_lin_r;lia.
Qed.

Lemma upper_height w a d i (loc:site w a d) (gt:(145<i)%nat) :
  (height (a-Z.of_nat i) d + 138 <= i)%nat.
Proof.
  pose proof (known _ _ _ loc) as k. destruct loc as [_ [[p g] _]].
  set (t:=height (a-Z.of_nat i) d).
  assert (bound:(t<=d)%nat) by apply low_height.
  set (u:=Nat.min w t).
  assert (div:(bits u|Z.of_nat i-138)).
  { replace (Z.of_nat i-138) with (a-138-(a-Z.of_nat i)) by ring.
    apply Z.divide_sub_r;[apply (lower _ w);[apply Nat.le_min_l|assumption]|
      apply (lower _ t);[apply Nat.le_min_r|apply low_cost]]. }
  pose proof (Z.divide_pos_le (bits u) (Z.of_nat i-138) ltac:(lia) div).
  pose proof (ord_above u). unfold u in *;lia.
Qed.

(* 137 is independent of the depth. This is stronger than the uniform
   triangular budget when the same ordinary address is held fixed. *)
Definition paid k a d i j := exists v,(v<=fee a d (S i)+137)%nat /\ edge v j (headrow k a d i).
Definition read145 k w a d j := exists v,(v<=w+276)%nat /\ edge v j (headrow k a d 145).
Definition packet k d i (n:nat) :=
  exists p l r:nat,paid k 138 d i p /\ paid k 138 (S d) i l /\
    paid k (138+bits d) (S d) i r /\ (p=l+r+n)%nat.

Lemma ready k w a d j (loc:site w a d) :
    read145 k w a d j -> paid k a d 145 j.
Proof.
  intros [v [q t]]. exists v. split;[change (v<=fee a d 146+137)%nat|assumption].
  rewrite (first_fee _ _ _ loc);lia.
Qed.

Lemma advance k w a d i j (loc:site w a d) (lo:(145<=i)%nat) (p:paid k a d i j) :
   paid k a d (S i) (tag a d (S i)+j)%nat.
Proof.
  destruct p as [v [bound top]]. set (h:=height (a-Z.of_nat (S i)) d).
  exists (h+v)%nat. split.
  - change (h+v<=h+fee a d (S i)+137)%nat. lia.
  - cbn [headrow]. apply edge_shift;[apply factor_edge;assumption|].
    intro t. rewrite scale_at.
    apply (lower _ (S i+fee a d (S i))%nat).
    + pose proof (upper_height w a d (S i) loc ltac:(lia)). unfold h;lia.
    + rewrite concat. apply times_dvd;[unfold weight;exists (phase (S i)*Z.of_nat (FlatRoster.bin k (S i)));ring|
          apply base_floor].
Qed.

Lemma full k d n (h:(8<=d)%nat) p l r
    (up:read145 k d 138 d p) (le:read145 k (S d) 138 (S d) l)
    (ri:read145 k d (138+bits d) (S d) r) (eq:(p=l+r+n)%nat) :
    drops k 138 d n.
Proof.
  pose proof (ordinary d h) as a. pose proof (ordinary (S d) ltac:(lia)) as b.
  pose proof (displaced d h) as c.
  assert (q:forall i,(145<=i)%nat -> packet k d i n).
  { intros i high. induction high as [|i high ih].
    - exists p,l,r. split;[exact (ready _ _ _ _ _ a up)|].
      split;[exact (ready _ _ _ _ _ b le)|split;[exact (ready _ _ _ _ _ c ri)|auto]].
    - destruct ih as [x [y [z [P [Q [R T]]]]]].
      refine (ex_intro _ _ (ex_intro _ _ (ex_intro _ _
        (conj (advance _ _ _ _ _ _ a high P) (conj (advance _ _ _ _ _ _ b high Q)
          (conj (advance _ _ _ _ _ _ c high R) _)))))).
      pose proof (distribute 138 d (S i));lia. }
  specialize (q (Nat.max k 145) ltac:(lia)).
  destruct q as [x [y [z [[i [_ P]] [[j [_ Q]] [[m [_ R]] T]]]]]].
  apply (unwind k 138 d (Nat.max k 145) n ltac:(lia)).
  exists x,y,z. split;[exists i;auto|split;[exists j;auto|split;[exists m;auto|auto]]].
Qed.
