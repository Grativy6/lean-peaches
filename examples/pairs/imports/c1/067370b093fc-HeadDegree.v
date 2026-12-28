From Stdlib Require Import Arith PeanoNat ZArith Lia Bool Ring List.
Require Import PolynomialRows SplitRows ThreeCorners Segment ScaledRows WordScale
               MixedTail SmallWeights RawPrefix ReadingLayer.
Require WordLifts FlatRoster.
Import ListNotations.
Open Scope Z_scope.

(* The degree is recorded directly on the original interpolant,
   with no constraint on its order relative to the degree. *)
Definition preciseOrder h x := (bits h|x) /\ ~(bits (S h)|x).
Definition rank n p := exists h,edge h n p.
Definition drops k (a:Z) d (n:nat) :=
  exists i j l:nat,
    rank i (headrow k a d k) /\
    rank j (headrow k a (S d) k) /\
    rank l (headrow k (a+bits d) (S d) k) /\
    (i=j+l+n)%nat.

Lemma one_step v x (a:preciseOrder v x) : exists u,x=bits v*(1+2*u).
Proof.
  destruct a as [[t e] no].
  pose proof (Z.div_mod t 2 ltac:(lia)). pose proof (Z.mod_pos_bound t 2 ltac:(lia)).
  destruct (Z.eq_dec (t mod 2) 0) as [even|odd].
  - exfalso. apply no. rewrite twice. exists (t/2).
    assert (t=2*(t/2)) by lia. replace x with ((2*(t/2))*bits v) by (rewrite e;nia). ring.
  - exists (t/2). rewrite Z.mul_comm. rewrite e. f_equal. lia.
Qed.
Lemma sure v x (e:exists u,x=bits v*(1+2*u)) : preciseOrder v x.
Proof.
  destruct e as [u ->]. split.
  - exists (1+2*u). ring.
  - intros [k p]. rewrite twice in p.
    assert (1+2*u=2*k) by (apply (Z.mul_reg_l _ _ _ (nonzero v));rewrite p;ring). lia.
Qed.
Lemma exact_prod u v x y (a:preciseOrder u x) (b:preciseOrder v y) : preciseOrder (u+v) (x*y).
Proof.
  split.
  - rewrite concat. apply times_dvd;[apply a|apply b].
  - apply times_exact;[apply one_step,a|apply b].
Qed.
Lemma bounded_price d x h (a:(h<=d)%nat) (b:(bits h|x)) : (h<=height x d)%nat.
Proof.
  destruct (height_cases x d) as [[lt q]|[e _]];[|lia].
  destruct (le_dec h (height x d));[assumption|exfalso].
  apply (proj2 (sure _ _ q)), (lower _ h);lia || assumption.
Qed.
Lemma exact_height x d h (a:preciseOrder h x) (b:(h<=d)%nat) : height x d=h.
Proof.
  pose proof (bounded_price d x h b (proj1 a)).
  destruct (le_dec (height x d) h);[lia|exfalso].
  apply (proj2 a),(lower _ (height x d));[lia|apply low_cost].
Qed.
Lemma coarse h x (e:~(bits h|x)) : exists j,(j<h)%nat /\ preciseOrder j x.
Proof.
  destruct (height_cases x h) as [[lo eq]|[_ dv]];[|contradiction].
  exists (height x h);split;[assumption|apply sure,eq].
Qed.

Lemma deg_unique x y p : rank x p -> rank y p -> x=y.
Proof.
  intros [v a] [u b].
  destruct (below _ _ _ _ _ a b). destruct (below _ _ _ _ _ b a). lia.
Qed.
Lemma drop_unique k a d x y : drops k a d x -> drops k a d y -> x=y.
Proof.
  intros [p [l [r [u [v [w e]]]]]] [P [L [R [U [V [W E]]]]]].
  pose proof (deg_unique _ _ _ u U). pose proof (deg_unique _ _ _ v V).
  pose proof (deg_unique _ _ _ w W). lia.
Qed.

Lemma find_rank p : (forall j,atC p j=0) \/ exists n,rank n p.
Proof.
  induction p as [|a p ih].
  - left;apply void.
  - destruct ih as [all|[j [h [flo [bad later]]]]].
    + destruct (Z.eq_dec a 0) as [->|ne].
      * left. intros [|j];[reflexivity|exact (all j)].
      * right. destruct (extract a ne) as [v t].
        assert (u:preciseOrder (depth a) a) by (apply sure;exists v;rewrite t at 1;ring).
        exists O,(depth a). split.
        -- intros [|j];[apply u|change (bits (depth a)|atC p j);rewrite all;apply Z.divide_0_r].
        -- split;[apply u|]. intros [|j] gt;[lia|].
           change (bits (S (depth a))|atC p j). rewrite all;apply Z.divide_0_r.
    + right. destruct (Z.BoolSpec_divide (bits h) a) as [ok|no].
      * exists (S j),h. split;[intros [|i];[exact ok|apply flo]|].
        split;[assumption|]. intros [|i] gt;[lia|apply later;lia].
      * destruct (coarse h _ no) as [v [lt [m n]]].
        exists O,v. split;[intros [|i];[exact m|apply (lower _ h);[lia|apply flo]]|].
        split;[exact n|]. intros [|i] gt;[lia|apply (lower _ h);[lia|apply flo]].
Qed.

Lemma even_or_next d x (h:(bits d|x)) :
  (bits (S d)|x) \/ (bits (S d)|x-bits d).
Proof.
  destruct h as [u e].
  pose proof (Z.div_mod u 2 ltac:(lia)). pose proof (Z.mod_pos_bound u 2 ltac:(lia)).
  rewrite twice. destruct (Z.eq_dec (u mod 2) 0).
  - left;exists (u/2). assert (u=2*(u/2)) by lia. rewrite e. nia.
  - right;exists (u/2). assert (u=2*(u/2)+1) by lia. rewrite e. nia.
Qed.

Lemma no_bit d : ~(bits (S d)|bits d).
Proof. apply (proj2 (sure d (bits d) ltac:(exists 0;ring))). Qed.

Lemma tag_true a d i :
  tag a d i=1%nat <-> (bits d|a-Z.of_nat i).
Proof.
  unfold tag. destruct (Nat.eqb_spec (height (a-Z.of_nat i) d) d) as [e|n].
  - split;[intro;rewrite <-e at 1;apply low_cost|trivial].
  - split;[discriminate|]. intro u. pose proof (bounded_price d _ d ltac:(lia) u).
    pose proof (ThreeCorners.low_height (a-Z.of_nat i) d). lia.
Qed.

Lemma distribute a d i :
 (tag a d i=tag a (S d) i+tag (a+bits d) (S d) i)%nat.
Proof.
  assert (form:forall z e, tag z e i=0%nat \/ tag z e i=1%nat).
  { intros z e. unfold tag. destruct (Nat.eqb _ _);auto. }
  assert (p:tag a d i=1%nat <->
    tag a (S d) i=1%nat \/ tag (a+bits d) (S d) i=1%nat).
  { rewrite !tag_true. replace (a+bits d-Z.of_nat i) with (a-Z.of_nat i+bits d) by ring.
    split.
    - intro h.
      destruct (even_or_next _ _ h) as [g|g];[auto|right].
      rewrite twice in *. destruct g as [u e]. exists (u+1). nia.
    - intros [l|r];[apply (lower _ (S d));[lia|assumption]|].
      pose proof (lower d (S d) _ ltac:(lia) r) as t.
      replace (a-Z.of_nat i) with (a-Z.of_nat i+bits d-bits d) by ring.
      apply Z.divide_sub_r;[exact t|apply Z.divide_refl]. }
  assert (no:tag a (S d) i=1%nat -> tag (a+bits d) (S d) i<>1%nat).
  { rewrite tag_true. intros l r. apply tag_true in r. apply (no_bit d).
    replace (bits d) with (a+bits d-Z.of_nat i-(a-Z.of_nat i)) by ring.
    apply Z.divide_sub_r;assumption. }
  pose proof (form a d);pose proof (form a (S d));pose proof (form (a+bits d) (S d)). lia.
Qed.

Definition dropAt k a d i (n:nat) :=
  exists p l r:nat, rank p (headrow k a d i) /\
   rank l (headrow k a (S d) i) /\ rank r (headrow k (a+bits d) (S d) i) /\
   (p=l+r+n)%nat.

Lemma rewind k a d i j (past:(k<=i)%nat) (r:rank j (headrow k a d (S i))) :
  exists m,rank m (headrow k a d i) /\ (j=tag a d (S i)+m)%nat.
Proof.
  assert (w:weight k (S i)=0).
  { unfold weight. rewrite FlatRoster.out by lia. rewrite Nat2Z.inj_0;ring. }
  destruct (find_rank (headrow k a d i)) as [empty|[m [v z]]].
  - destruct r as [b [_ [bad _]]]. exfalso;apply bad.
    cbn [headrow]. rewrite blend_at,scale_at,w. destruct j;[rewrite first|rewrite ReadingLayer.next];
      rewrite !empty;ring_simplify;apply Z.divide_0_r.
  - exists m. split;[exists v;assumption|].
    eapply deg_unique;[exact r|]. exists (height (a-Z.of_nat (S i)) d+v)%nat.
    cbn [headrow]. apply edge_shift;[apply factor_edge;assumption|].
    intro t. rewrite scale_at,w,Z.mul_0_l. apply Z.divide_0_r.
Qed.

Lemma unwind k a d i n (lo:(k<=i)%nat) (h:dropAt k a d i n) : drops k a d n.
Proof.
  induction lo as [|i u ih];[exact h|]. apply ih.
  destruct h as [p [l [r [m [x [y eq]]]]]].
  destruct (rewind _ _ _ _ _ u m) as [a1 [q1 e1]].
  destruct (rewind _ _ _ _ _ u x) as [a2 [q2 e2]].
  destruct (rewind _ _ _ _ _ u y) as [a3 [q3 e3]].
  exists a1,a2,a3. pose proof (distribute a d (S i)). split;[assumption|split;[assumption|split;[assumption|lia]]].
Qed.
