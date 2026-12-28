(* Import #120's tail and branch argument. Replace the small fixed
   bound on width by a parameter and replace both prefix tests. *)
From Stdlib Require Import Arith ZArith Lia Ring Bool List.
Require Import PolynomialRows SplitRows ThreeCorners Segment ScaledRows WordScale
  RawPrefix LowTape MixedTail LastRegion ShortClock SmallWeights ValueColumn CachedTape.
Open Scope bool_scope.
Open Scope Z_scope.

Definition approve (k:Z) n R ws capH a d (l:leaf) :=
 let c:=cutoff l in let v:=order l in let b:=moving l in
 let H:=width l in let x:=saved l in
 let f:=fee a d (S c) in let m:=(v+d-f)%nat in
 (0<=?a) && (a<?bits d) && (d<=?H)%nat && (H<=?capH)%nat &&
 (Z.of_nat c<?k) && (k<?bits H) && (Z.of_nat c<?a+bits d) &&
 (v+extra b d H+H<=?c+f)%nat && (v+d=?f+m)%nat &&
 shape n R ws a d c m b &&
 (if b then let p:=(m+(H-d))%nat in
   (0<=?x) && (x<?bits H) && (x mod bits d=?a)
     && ((x<=?Z.of_nat c) || (k<?x)) &&
     (p<=?n)%nat && (p<=?R)%nat && zero_at a d x p n ws
  else true).

Lemma leads k n R ws capH a d l : SmallWeights.aligned k R n ws ->
  approve (Z.of_nat k) n R ws capH a d l=true ->
  0<=a<bits d /\ (d<=width l<=capH)%nat /\
    Z.of_nat (cutoff l)<Z.of_nat k /\ Z.of_nat k<bits (width l) /\
    Z.of_nat (cutoff l)<a+bits d /\
    (moving l=true -> 0<=saved l<bits (width l) /\ saved l mod bits d=a /\
       (saved l<=Z.of_nat (cutoff l) \/ Z.of_nat k<saved l)) /\
    forall y, y mod bits d=a -> 0<=y<bits (width l) ->
         exists r, slope r (selected l y k) (disk (prefix k k) y (width l)).
Proof.
  destruct l as [c v b H x]. intro weights. unfold approve,selected. cbn [cutoff order moving width saved].
  set (m:=(v+d-fee a d (S c))%nat).
  repeat rewrite andb_true_iff. rewrite !Z.leb_le,!Z.ltb_lt,!Nat.leb_le,!Nat.eqb_eq.
  intros [[[[[[[[[[A B] D] E] F] G] I] L] J] T] X].
  pose proof (shape_ok _ _ _ _ _ _ _ _ _ weights (conj A B) I T) as [u [Q U]].
  assert (T0:slope v b (disk (prefix k c) a d)) by (replace v with u by lia;exact U).
  clear u Q U.
  assert (P:b=true -> 0<=x<bits H /\ x mod bits d=a /\
    (x<=Z.of_nat c \/ Z.of_nat k<x) /\ (bits (v+(H-d))|prefix k c x)).
  { intros ->. repeat rewrite andb_true_iff in X.
    rewrite orb_true_iff,!Z.leb_le,!Z.ltb_lt,Z.eqb_eq,!Nat.leb_le in X.
    destruct X as [[[[[[X0 X1] W] Y] M] Z0] Z1].
    split;[lia|]. split;[exact W|]. split;[exact Y|].
    unfold extra in L.
    pose proof (paid_point _ _ _ _ _ c _ _ _ M Z0 ltac:(lia) W weights Z1) as D0.
    unfold atWord in D0. replace (fee a d (S c)+(m+(H-d)))%nat with (d+(v+(H-d)))%nat in D0 by lia.
    rewrite concat in D0. destruct D0 as [s S0]. exists s.
    apply (Z.mul_reg_l _ _ (bits d) (nonzero _)). rewrite S0;ring. }
  split;[lia|]. split;[lia|]. split;[lia|]. split;[lia|]. split;[lia|].
  split;[intro Q;specialize (P Q);tauto|].
  intros y Y R0.
  destruct (old _ _ _ _ _ _ x y D T0 ltac:(intro Q;specialize (P Q);tauto) Y R0)
      as [r [M V]].
  assert (U:ready k y H c (b && (y=?x))).
  { exists r,(fee a d (S c));split;[lia|]. split;[exact V|apply paid;assumption]. }
  destruct (future k y H c _ k R0 G ltac:(lia) U) as [s [t [_ [Z _]]]].
  - rewrite Bool.andb_true_iff,Z.eqb_eq. intros [Q ->];apply (P Q).
  - now exists s.
Qed.
