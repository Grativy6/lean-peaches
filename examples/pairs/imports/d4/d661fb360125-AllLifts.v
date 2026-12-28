From Stdlib Require Import Arith ZArith Lia List.
Require Import FalseRows OneSided PolynomialRows FineCells Read46.
Require RowScale.
Open Scope nat_scope.

Lemma pos d : 0<2^d.
Proof. pose proof (Nat.pow_nonzero 2 d ltac:(lia));lia. Qed.

Lemma compare_low a b x y : a<=b -> x mod 2^b=y mod 2^b -> x mod 2^a=y mod 2^a.
Proof.
  intros l h. replace b with (a+(b-a)) in h by lia. rewrite Nat.pow_add_r in h.
  now apply (OneSided.restrict _ _ _ _ h).
Qed.

Lemma low r v : cell r v -> forall x,address r x mod 2^13=r.
Proof.
  intros c x. unfold address. rewrite (Nat.mul_comm _ x),Nat.Div0.mod_add.
  exact (Nat.mod_small _ _ (proj1 (unpack _ _ c))).
Qed.

Lemma decompose r n : n mod 2^13=r -> n=address r (n/2^13).
Proof.
  intros <-. unfold address. rewrite Nat.add_comm. exact (Nat.div_mod n (2^13) (Nat.pow_nonzero 2 13 ltac:(lia))).
Qed.

Lemma low_split n y w j : n mod 2^w=y mod 2^w ->
   (n mod 2^(w+j)=y mod 2^(w+j) <-> n/2^w mod 2^j=y/2^w mod 2^j).
Proof.
  intro h. rewrite Nat.pow_add_r,!Nat.Div0.mod_mul_r,h.
  rewrite Nat.add_cancel_l, Nat.mul_cancel_l by (apply Nat.pow_nonzero;lia). tauto.
Qed.

Lemma translated r v : cell r v -> forall n y,
    n mod 2^13=r -> y mod 2^13=r -> forall t,
    (RowScale.ways n 46 mod 2^(v+t)=RowScale.ways y 46 mod 2^(v+t) <->
       n mod 2^(13+t)=y mod 2^(13+t)).
Proof.
  intros c n y a b t. rewrite (low_split n y 13 t ltac:(congruence)).
  rewrite <-(precision _ _ c (n/2^13) (y/2^13) t).
  unfold valueAt. rewrite <-(decompose _ _ a),<-(decompose _ _ b). tauto.
Qed.

Lemma divisible n d : n mod 2^d=0 <-> Nat.divide (2^d) n.
Proof.
  split.
  - intro h. exists (n/2^d). rewrite Nat.mul_comm. pose proof (Nat.div_mod n _ (Nat.pow_nonzero 2 d ltac:(lia))). lia.
  - intros [m ->]. apply Nat.Div0.mod_mul.
Qed.

Lemma down n d : n mod 2^(d+1)=2^d -> n mod 2^d=0.
Proof.
  intro h. rewrite Nat.pow_add_r in h.
  rewrite <-(small_mod n (2^d) (2^1)), h. apply Nat.Div0.mod_same.
Qed.

Lemma changed n d : n mod 2^d=0 -> n mod 2^(d+1)<>0 -> n mod 2^(d+1)=2^d.
Proof.
  rewrite Nat.pow_add_r. change (2^1) with 2.
  rewrite Nat.Div0.mod_mul_r. intro h. rewrite h.
  pose proof (Nat.mod_upper_bound (n/2^d) 2 ltac:(lia)).
  destruct (Nat.eq_dec (n/2^d mod 2) 0).
  - rewrite e;lia.
  - replace (n/2^d mod 2) with 1 by lia. lia.
Qed.

Lemma separates x j : (x+2^j) mod 2^(j+1) <> x mod 2^(j+1).
Proof.
  intro h. apply translation in h.
  rewrite Nat2Z.inj_add,Nat2Z.inj_pow in h.
  replace (Z.of_nat x + (Z.of_nat 2^Z.of_nat j) - Z.of_nat x)%Z with (bits j) in h by
    (unfold bits;change (Z.of_nat 2) with 2%Z;ring).
  rewrite concat in h. change (bits 1) with 2%Z in h.
  destruct h as [m M]. assert (e:(1=m*2)%Z).
  { apply (proj1 (Z.mul_cancel_l _ _ (bits j) (nonzero j))). rewrite Z.mul_1_r. rewrite M at 1. ring. }
  lia.
Qed.

Theorem exists_exact r v : cell r v -> forall t,
   exists n, n mod 2^13=r /\ RowScale.ways n 46 mod 2^(v+t+1)=2^(v+t).
Proof.
  intros c t. destruct (reached _ _ c (t+1)) as [x h].
  rewrite Nat.add_assoc in h. apply divisible in h.
  exists (address r (x+2^t)). split;[exact (low _ _ c _)|]. apply changed.
  - change (valueAt r (x+2^t) mod 2^(v+t)=0).
    pose proof (compare_low (v+t) (v+t+1) (valueAt r x) 0 ltac:(lia)) as b.
    rewrite !Nat.Div0.mod_0_l in b. transitivity (valueAt r x mod 2^(v+t));[|exact (b h)].
    apply (proj2 (precision _ _ c _ _ _)).
    replace (x+2^t) with (x+1*2^t) by lia. apply Nat.Div0.mod_add.
  - intro e. apply (separates x t).
    apply (proj1 (precision _ _ c _ _ _)). rewrite Nat.add_assoc.
    rewrite h. exact e.
Qed.
