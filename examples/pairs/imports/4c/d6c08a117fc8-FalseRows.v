(* An ordinary row giving the same two remainders. Unlike the hit test,
   the two remainders survive every positive step below. *)
From Stdlib Require Import Arith ZArith Lia.
Require Import PolynomialRows RowScale OddArithmetic.
Open Scope nat_scope.

Fixpoint fac k := match k with O=>1 | S j => S j * fac j end.
Lemma cast k : Z.of_nat (fac k)=fact k.
Proof. induction k;[reflexivity|]. cbn [fac fact]. now rewrite Nat2Z.inj_mul,IHk. Qed.
Lemma fac_pos k : 0<fac k.
Proof. induction k;cbn [fac];nia. Qed.
Lemma above k n : 0<k -> n<ways n k.
Proof.
  intro h. pose proof (RowScale.larger n 1 k h). destruct n as [|n].
  - change (ways 0 1) with 1 in *. lia.
  - pose proof (RowScale.middle n). lia.
Qed.

Lemma difference k x y : exists z, (poly k x - poly k y=(x-y)*z)%Z.
Proof.
  destruct k as [|k];[exists 0%Z;cbn [poly];ring|].
  destruct (monic (S k)) as [_ [_ h]]. destruct (h y) as [g [_ e]].
  exists (g x). exact (e x).
Qed.

Lemma period k m n j y : y=n+fac k*m*j -> ways n k<ways y k ->
  exists q, 0<q /\ ways y k=ways n k+m*q.
Proof.
  intros E a.
  destruct (difference k (Z.of_nat y) (Z.of_nat n)) as [z H].
  rewrite !poly_eq,<-cast in H.
  assert (b:(Z.of_nat y-Z.of_nat n=Z.of_nat (fac k)*Z.of_nat m*Z.of_nat j)%Z).
  { rewrite E,Nat2Z.inj_add,!Nat2Z.inj_mul. ring. }
  rewrite b in H.
  assert (c:(Z.of_nat (ways y k) - Z.of_nat (ways n k)= Z.of_nat m*(Z.of_nat j*z))%Z).
  { apply (proj1 (Z.mul_cancel_l _ _ (Z.of_nat (fac k)) ltac:(pose proof (fac_pos k);lia))).
    rewrite Z.mul_sub_distr_l,H. ring. }
  assert (d:(0<Z.of_nat j*z)%Z).
  { destruct (Z_lt_ge_dec 0 (Z.of_nat j*z));[assumption|].
    assert (u:(Z.of_nat m*(Z.of_nat j*z)<=0)%Z) by (apply Z.mul_nonneg_nonpos;lia).
    lia. }
  exists (Z.to_nat (Z.of_nat j*z)). split;[lia|]. apply Nat2Z.inj.
  rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Z2Nat.id by lia. lia.
Qed.

Definition step k m n := fac k*(m*(2*ways n k)).
Definition later k m n j := n+step k m n*(j+1).
Definition imitates k m n y :=
  n mod m=y mod m /\ ways n k mod m=ways y k mod m /\
  (exists q, 0<q /\ ways y k=ways n k*(2*q+1)) /\ forall p, ways y k<>2^p.

Lemma step_pos k n m : 0<m -> 0<step k m n.
Proof.
  intro h. unfold step. pose proof (fac_pos k).
  pose proof (RowScale.larger n 0 k ltac:(lia)). cbn [ways] in *. nia.
Qed.

Lemma fails a b q : 0<q -> b=a*(2*q+1) -> forall p, b<>2^p.
Proof.
  intros h -> p E.
  assert (D:Nat.divide (2*q+1) (power p)) by (exists a;exact (eq_sym E)).
  pose proof (Nat.gcd_greatest _ _ _ (Nat.divide_refl _) D) as G.
  rewrite odd_coprime in G. apply Nat.divide_1_r in G. lia.
Qed.

Theorem copy k m n j : 0<k -> 0<m ->
  n+j+1<=later k m n j /\ imitates k m n (later k m n j).
Proof.
  intros hk hm. pose proof (step_pos k n m hm).
  assert (hi:ways n k<ways (later k m n j) k).
  { refine (Nat.le_lt_trans _ _ _ _ (above k _ hk)). unfold later.
    assert (A:ways n k<=step k m n).
    { unfold step. pose proof (fac_pos k).
      assert (P:ways n k<=m*(2*ways n k)) by nia. nia. }
    nia. }
  destruct (period k (m*(2*ways n k)) n (j+1) (later k m n j) eq_refl hi) as [q [p Q]].
  assert (e:ways (later k m n j) k=ways n k*(2*(m*q)+1)) by (rewrite Q;ring).
  split;[unfold later;nia|]. unfold imitates. split.
  - unfold later,step. replace (fac k*(m*(2*ways n k))*(j+1)) with
       ((fac k*(2*ways n k)*(j+1))*m) by ring.
    now rewrite Nat.Div0.mod_add.
  - split.
    + rewrite Q. replace (m*(2*ways n k)*q) with (2*ways n k*q*m) by ring.
      now rewrite Nat.Div0.mod_add.
    + split;[exists (m*q);split;[nia|exact e]|exact (fails _ _ (m*q) ltac:(nia) e)].
Qed.
