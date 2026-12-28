(* An affine address and one old moving branch both refine by the same
   capped order. Equality of low words is measured at their declared width. *)
From Stdlib Require Import ZArith Arith Lia Ring.
Require Import PolynomialRows SplitRows ThreeCorners ScaledRows.
Open Scope Z_scope.

Lemma height_cases x d :
  ((height x d<d)%nat /\ exists u, x=bits (height x d)*(1+2*u)) \/
  (height x d=d /\ (bits d|x)).
Proof.
  revert x;induction d;intro x.
  - right;split;[easy|apply Z.divide_1_l].
  - cbn [height]. pose proof (Z.div_mod x 2 ltac:(lia)) as E.
    destruct (Z.eqb_spec (x mod 2) 0) as [V|V].
    + destruct (IHd (x/2)) as [[H [u U]]|[H [u U]]].
      * left;split;[lia|]. exists u;rewrite twice. rewrite U,V in E;nia.
      * right;rewrite H;split;[easy|]. exists u;rewrite twice. rewrite U,V in E;nia.
    + left;split;[lia|]. exists (x/2).
      change (x=1*(1+2*(x/2))).
      pose proof (Z.mod_pos_bound x 2 ltac:(lia));lia.
Qed.

Lemma small_height x d : -bits d<x<bits d -> x<>0 ->
  (height x d<d)%nat /\ exists u,x=bits (height x d)*(1+2*u).
Proof.
  intros B N. destruct (height_cases x d) as [Y|[_ [u U]]];[exact Y|].
  pose proof (positive d). destruct (Z.lt_trichotomy u 0);nia.
Qed.

Lemma scale_gap j d : (j<d)%nat -> exists z,bits d=bits j*2*z.
Proof.
  intro E. destruct (raise_bits (S j) d E) as [z Z0].
  exists z. rewrite twice in Z0. rewrite Z0;ring.
Qed.

Lemma factor_at y j d :
  0<=y<bits d -> 0<=j<bits d ->
  slope (height (y-j) d) (y=?j) (fun t=>y+bits d*t-j).
Proof.
  intros Y J. destruct (Z.eqb_spec y j) as [E|N].
  - subst j. replace (height (y-y) d) with d.
    + split.
      * exists 0;split;[ring|discriminate].
      * intros t h;exists 0;unfold digit;ring.
    + rewrite Z.sub_diag. clear Y J. induction d;[easy|].
      cbn [height];change (S d=S (height 0 d));now f_equal.
  - destruct (small_height (y-j) d ltac:(lia) ltac:(lia)) as [L [u U]].
    split.
    + exists (1+2*u);split;[now rewrite Z.mul_0_r,Z.add_0_r|intros;exists u;reflexivity].
    + intros t h;destruct (scale_gap _ _ L) as [z Z0]; exists z;unfold digit;rewrite Z0;ring.
Qed.

Lemma idle v f u e : slope v false f ->
  slope v false (fun t=>f (u+bits e*t)).
Proof.
  intro F;split;[apply (at_zero _ _ _ F)|].
  intros t h. destruct (proj2 F (u+bits e*t) (bits e*h)) as [w W].
  exists (w*bits e). rewrite Z.mul_add_distr_l,Z.add_assoc,W;unfold digit;ring.
Qed.

Lemma refine v e f r u : slope v true f -> (bits (v+e)|f r) ->
    -bits e<u-r<bits e ->
    exists q,(q<=e)%nat /\ slope (v+q) (u=?r) (fun t=>f (u+bits e*t)).
Proof.
  intros F [a A] B;rewrite concat in A.
  destruct (Z.eqb_spec u r) as [->|N].
  - exists e;split;[lia|]. unfold slope;rewrite concat;split.
    + exists a. rewrite Z.mul_0_r,Z.add_0_r,A;split;[ring|discriminate].
    + intros t h. destruct (proj2 F (r+bits e*t) (bits e*h)) as [w W].
      exists w;rewrite Z.mul_add_distr_l,Z.add_assoc,W;ring.
  - destruct (small_height (u-r) e ltac:(lia) ltac:(lia)) as [L [i I]].
    set (q:=height (u-r) e) in *.
    destruct (scale_gap _ _ L) as [z Z0].
    exists q;split;[lia|]. unfold slope;rewrite concat;split.
    + destruct (proj2 F r (u-r)) as [w W]. cbn [digit] in W.
      replace (r+(u-r)) with u in W by ring. rewrite I in W.
      exists (1+2*(a*z+i+w+2*i*w)). split;[|intros; eexists;reflexivity].
      rewrite Z.mul_0_r,Z.add_0_r.
      replace (f u) with (f u-f r+f r) by ring;rewrite W,A,Z0;ring.
    + intros t h. destruct (proj2 F (u+bits e*t) (bits e*h)) as [w W].
      exists (z*(1+2*w)). rewrite Z.mul_add_distr_l,Z.add_assoc,W,Z0;unfold digit;ring.
Qed.

Lemma on_word a d H z :
   z mod bits d=a -> 0<=z<bits H -> (d<=H)%nat ->
   exists u, z=a+bits d*u /\ 0<=u<bits (H-d).
Proof.
  intros A Z0 E. exists (z/bits d).
  pose proof (Z.div_mod z (bits d) (nonzero d)) as D.
  rewrite A in D. split;[lia|].
  split;[apply Z.div_pos; [lia|apply positive]|].
  apply Z.div_lt_upper_bound; [apply positive|].
  rewrite <-concat. replace (d+(H-d))%nat with H by lia;lia.
Qed.

Definition disk (f:line) a d : line := fun u=>f (a+bits d*u).
Definition extra (b:bool) d H := if b then (H-d)%nat else O.

Lemma old f a d H v b x y :
   (d<=H)%nat -> slope v b (disk f a d) ->
   (b=true -> x mod bits d=a /\ 0<=x<bits H /\ (bits (v+(H-d)) | f x)) ->
   y mod bits d=a -> 0<=y<bits H ->
   exists r,(r<=v+extra b d H)%nat /\ slope r (b && (y=?x)) (disk f y H).
Proof.
  intros E F X Y B. destruct (on_word _ _ _ _ Y B E) as [u [U Ub]].
  assert (T: forall t,disk (disk f a d) u (H-d) t = disk f y H t).
  { intro t;unfold disk. rewrite U. f_equal. replace (bits H) with (bits d*bits (H-d))
        by (rewrite <-concat;f_equal;lia). ring. }
  destruct b.
  - destruct (X eq_refl) as [L [R A]].
    destruct (on_word _ _ _ _ L R E) as [s [S0 Sb]].
    assert (D:(bits (v+(H-d))|disk f a d s)) by (unfold disk;now rewrite <-S0).
    destruct (refine _ _ _ _ u F D ltac:(lia)) as [q [M W]].
    exists (v+q)%nat;split;[cbn [extra];lia|].
    change (slope (v+q) (y=?x) (disk f y H)).
    replace (y=?x) with (u=?s).
    + eapply slope_same;[exact W|exact T].
    + pose proof (positive d). destruct (Z.eqb_spec u s), (Z.eqb_spec y x);try reflexivity;exfalso;nia.
  - exists v; split;[cbn [extra];lia|].
    eapply slope_same;[exact (idle _ _ u (H-d) F)|exact T].
Qed.
