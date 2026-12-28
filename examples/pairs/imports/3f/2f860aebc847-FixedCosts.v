(* Every address on the followed branch is 138 mod 256. Below 138
   the nearest pole is 10 and the next nearest is 74. *)
From Stdlib Require Import ZArith Lia Arith List Ring.
Require Import PolynomialRows SplitRows ThreeCorners ScaledRows WordScale
   Segment RawPrefix MixedTail ForkModel Minima ForkTail ScanWidth.
Open Scope Z_scope.

Definition here y := 138+256*y.
Definition depthAt s := (8+s)%nat.
Definition orderAt s := (140+2*s)%nat.
Definition inputAt s := (7+2*s)%nat.
Definition index (k:nat) (a:Z) (d m:nat) :=
   degree (full k a d) (samples k a d+m).
Definition cost i := height (138-Z.of_nat i) 8.
Definition total n := fee 138 8 n.

Lemma eight i : (i<138)%nat ->
    (cost i<8)%nat /\ exists z, 138-Z.of_nat i=bits (cost i)*(1+2*z).
Proof.
  intro H. apply small_height;change (bits 8) with 256 || idtac;lia.
Qed.
Lemma exact_cost i y : (i<138)%nat ->
    exists z, here y-Z.of_nat i=bits (cost i)*(1+2*z).
Proof.
  intro H. destruct (eight i H) as [L [z Z0]].
  destruct (scale_gap _ _ L) as [u U].
  exists (z+u*y). unfold here. change (bits 8) with 256 in U.
  replace (138+256*y-Z.of_nat i) with (138-Z.of_nat i+256*y) by ring.
  rewrite Z0. replace 256 with (bits (cost i)*2*u) by (symmetry;exact U). ring.
Qed.

Lemma known a d r : (r<d)%nat -> (exists z, a=bits r*(1+2*z)) ->
   height a d=r.
Proof.
  intros H [z E]. destruct (height_cases a d) as [[T [u U]]|[T U]].
  - destruct (Nat.lt_trichotomy r (height a d)) as [L|[L|L]];[|lia|].
    + destruct (scale_gap _ _ L) as [v V].
      assert (1+2*z=2*v*(1+2*u)).
      { apply (proj1 (Z.mul_cancel_l _ _ (bits r) (nonzero _))).
        rewrite <-E. transitivity (bits (height a d)*(1+2*u));[exact U|rewrite V;ring]. }
      lia.
    + destruct (scale_gap _ _ L) as [v V].
      assert (1+2*u=2*v*(1+2*z)).
      { apply (proj1 (Z.mul_cancel_l _ _ (bits (height a d)) (nonzero _))).
        rewrite <-U. transitivity (bits r*(1+2*z));[exact E|rewrite V;ring]. }
      lia.
  - destruct (lower _ _ _ H U) as [v V]. rewrite twice in V.
    assert (1+2*z=v*2).
    { apply (proj1 (Z.mul_cancel_l _ _ (bits r) (nonzero _))). rewrite <-E,V;ring. }
    lia.
Qed.

Lemma fee_at y s n : (n<=138)%nat -> fee (here y) (depthAt s) n=total n.
Proof.
  unfold total. induction n;[easy|]. intro L. cbn [fee]. rewrite IHn by lia.
  f_equal. apply (known _ _ (cost n));[unfold depthAt;pose proof (proj1 (eight n ltac:(lia)));lia|].
  apply exact_cost;lia.
Qed.

Definition clip i := Nat.min (cost i) 5.
Fixpoint bill (n:nat) := match n with O=>O | S i=>(clip i+bill i)%nat end.

Lemma facts : total 138=135%nat /\ bill 138=132%nat /\ total 3=4%nat.
Proof. vm_compute;auto. Qed.
Lemma small (i:nat) : (1<=i<138)%nat ->
   (clip i<=i+1)%nat /\ (Nat.log2 i<=7)%nat /\
   (cost i+Nat.log2 i<=i+2)%nat /\
   ((3<=i)%nat -> (cost i+Nat.log2 i<=i+1)%nat).
Proof.
  intro I. assert (check: forallb (fun j=>
    (Nat.leb (clip j) (j+1) && Nat.leb (Nat.log2 j) 7 &&
     Nat.leb (cost j+Nat.log2 j) (j+2) &&
     (Nat.ltb j 3 || Nat.leb (cost j+Nat.log2 j) (j+1)))%bool)
      (seq 1 137)=true) by (vm_compute;reflexivity).
  apply forallb_forall with (x:=i) in check;[|apply in_seq;lia].
  rewrite !Bool.andb_true_iff,Bool.orb_true_iff,!Nat.leb_le,Nat.ltb_lt in check. lia.
Qed.
