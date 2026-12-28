(* Carry a verified prefix to any later index without iterating to K. *)
From Stdlib Require Import ZArith Lia Arith Ring.
Require Import PolynomialRows SplitRows ThreeCorners Segment ScaledRows WordScale RawPrefix LowTape.
Open Scope bool_scope.
Open Scope Z_scope.

Fixpoint fee a d m :=
 match m with
 | O=>O
 | S i=>(height (a-Z.of_nat i) d+fee a d i)%nat
 end.

Lemma low_cost x d : (bits (height x d)|x).
Proof.
  destruct (height_cases x d) as [[_ [u H]]|[H U]].
  - rewrite H at 2. apply Z.divide_factor_l.
  - now rewrite H.
Qed.

Lemma paid a d y H m : y mod bits d=a -> (d<=H)%nat ->
   deep (fee a d m) (disk (falling m) y H).
Proof.
  intros Y E;induction m;[apply deep_const,Z.divide_1_l|].
  change (deep (height (a-Z.of_nat m) d+fee a d m)
      (fun t=>(y+bits H*t-Z.of_nat m)*disk (falling m) y H t)).
  apply deep_times;[|assumption].
  pose proof (low_height (a-Z.of_nat m) d) as L.
  split.
  - rewrite Z.mul_0_r,Z.add_0_r.
    replace (y-Z.of_nat m) with ((a-Z.of_nat m)+(y-a)) by ring.
    apply Z.divide_add_r;[apply low_cost|].
    apply (lower _ d _ L);rewrite <-Y. rewrite (Z.mod_eq _ _ (nonzero d)).
    exists (y/bits d);ring.
  - intros t h. replace (y+bits H*(t+h)-Z.of_nat m-(y+bits H*t-Z.of_nat m))
        with (bits H*h) by ring.
    apply Z.mul_divide_mono_r,raise_bits;lia.
Qed.

Definition ready k y H i b :=
  exists r p,(r+H<=i+p)%nat /\
    slope r b (disk (prefix k i) y H) /\ deep p (disk (falling (S i)) y H).

Lemma advance k y H i b : 0<=y<bits H -> Z.of_nat (S i)<bits H ->
   ready k y H i b -> (b=true -> y<>Z.of_nat (S i)) ->
   ready k y H (S i) (b || (y=?Z.of_nat (S i))).
Proof.
  intros Y I [r [p [R [F G]]]] N.
  pose proof (factor_at y (Z.of_nat (S i)) H Y ltac:(lia)) as D.
  pose proof (low_height (y-Z.of_nat (S i)) H) as L.
  set (q:=height _ _) in *.
  exists (r+q)%nat,(q+p)%nat. split;[lia|]. split.
  - pose proof (multiply _ _ _ _ _ _ F D (fun T=>proj2 (Z.eqb_neq _ _) (N T))) as U.
    assert (J:deep (S i) (fun _=>weight k (S i))).
    { apply deep_const;unfold weight;exists (phase (S i)*Z.of_nat (FlatRoster.bin k (S i)));ring. }
    pose proof (deep_times _ _ _ _ J G) as A.
    apply (deep_down (S i+p) (S (r+q)) _ ltac:(lia)) in A.
    eapply slope_same;[exact (preserve _ _ _ _ U A)|].
    intros t;unfold disk;cbn [prefix];ring.
  - exact (deep_times _ _ _ _ (deep_slope _ _ _ D) G).
Qed.

Definition later c y n := (Z.of_nat c <? y) && (y<=?Z.of_nat n).

Lemma future k y H c b n : 0<=y<bits H -> Z.of_nat k<bits H ->
   (c<=n<=k)%nat -> ready k y H c b ->
   (b=true -> y<=Z.of_nat c \/ Z.of_nat k<y) ->
   ready k y H n (b || later c y n).
Proof.
  intros Y K [L R] A N. induction L as [|i L J].
  - unfold later. destruct (Z.ltb_spec (Z.of_nat c) y),(Z.leb_spec y (Z.of_nat c));
      try lia; now rewrite Bool.orb_false_r.
  - assert (G:later c y (S i)=(later c y i || (y=?Z.of_nat (S i)))).
    { unfold later. destruct (Z.ltb_spec (Z.of_nat c) y),
        (Z.leb_spec y (Z.of_nat (S i))),(Z.leb_spec y (Z.of_nat i)),
        (Z.eqb_spec y (Z.of_nat (S i)));try reflexivity;lia. }
    rewrite G,Bool.orb_assoc.
    apply advance;[assumption|lia|apply J;lia|].
    rewrite Bool.orb_true_iff;intros [T|T];[specialize (N T);lia|].
    unfold later in T. apply Bool.andb_true_iff in T as [_ T]. apply Z.leb_le in T;lia.
Qed.

Record leaf := stop { cutoff:nat; order:nat; moving:bool; width:nat; saved:Z }.

Definition pass (n a:Z) (d:nat) (l:leaf) :=
  let c:=cutoff l in let v:=order l in let b:=moving l in
  let H:=width l in let x:=saved l in
  (0<=?a) && (a<?bits d) &&
  (d<=?H)%nat && (H<=?55)%nat &&
  (Z.of_nat c<?n) && (n<?bits H) && (Z.of_nat c<?a+bits d) &&
  (v+extra b d H+H <=? c+fee a d (S c))%nat &&
  checkDisk n a d c v b &&
  (if b then (0<=?x) && (x<?bits H) && (x mod bits d=?a)
         && ((x<=?Z.of_nat c) || (n<?x)) && checkPoint n x c (v+(H-d)) else true).

Definition selected l y k := (moving l && (y=?saved l)) || later (cutoff l) y k.

Lemma passes k a d l :
  pass (Z.of_nat k) a d l=true ->
  0<=a<bits d /\ (d<=width l<=55)%nat /\
    Z.of_nat (cutoff l)<Z.of_nat k /\ Z.of_nat k<bits (width l) /\
    Z.of_nat (cutoff l)<a+bits d /\
    (moving l=true -> 0<=saved l<bits (width l) /\ saved l mod bits d=a /\
       (saved l<=Z.of_nat (cutoff l) \/ Z.of_nat k<saved l)) /\
    forall y, y mod bits d=a -> 0<=y<bits (width l) ->
         exists r, slope r (selected l y k) (disk (prefix k k) y (width l)).
Proof.
  destruct l as [c v b H x]. unfold pass,selected. cbn [cutoff order moving width saved].
  repeat rewrite Bool.andb_true_iff. rewrite !Z.leb_le,!Z.ltb_lt,!Nat.leb_le.
  intros [[[[[[[[[A B] D] E] F] G] I] L] T] X].
  assert (P:b=true -> 0<=x<bits H /\ x mod bits d=a /\
    (x<=Z.of_nat c \/ Z.of_nat k<x) /\ (bits (v+(H-d))|prefix k c x)).
  { intros ->. repeat rewrite Bool.andb_true_iff in X.
    rewrite Bool.orb_true_iff,!Z.leb_le,!Z.ltb_lt,Z.eqb_eq in X.
    destruct X as [[[[U V] W] R] Y]. apply checked_point in Y;auto. }
  split;[lia|]. split;[lia|]. split;[lia|]. split;[lia|]. split;[lia|].
  split;[intro Q;specialize (P Q);tauto|].
  intros y Y R. apply checked_disk in T.
  destruct (old _ _ _ _ _ _ x y D T ltac:(intro Q;specialize (P Q);tauto) Y R)
      as [r [M V]].
  assert (U:ready k y H c (b && (y=?x))).
  { exists r,(fee a d (S c));split;[lia|]. split;[exact V|apply paid;assumption]. }
  destruct (future k y H c _ k R G ltac:(lia) U) as [s [t [_ [Z _]]]].
  - rewrite Bool.andb_true_iff,Z.eqb_eq. intros [Q ->];apply (P Q).
  - now exists s.
Qed.
