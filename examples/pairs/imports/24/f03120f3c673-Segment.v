(* Interpolate the cleared count at rows 0,...,k using integer pairs. *)
From Stdlib Require Import Arith ZArith Lia Ring.
Require Import ThreeCorners PolynomialRows SplitForm.
Require ShortPrice RowScale FlatRoster OddArithmetic.
Open Scope Z_scope.

Fixpoint poles i z :=
 match i with O=>C 1 | S j=>(z-@C (Z.of_nat j))*@poles j z end.
Fixpoint amount k z :=
 match k with O=>C 1 | S i=>poles k z+@C (Z.of_nat k)*@amount i z end.
Lemma poles_form i : form i 1 (poles i).
Proof. induction i;[easy|exact (mul_factor _ _ _ _ IHi)]. Qed.
Lemma amount_form k : form k 1 (amount k).
Proof.
  induction k;[easy|].
  exact (plus_form _ _ _ _ _ (poles_form (S k)) (up _ _ _ (mul_const _ _ _ (Z.of_nat (S k)) IHk))).
Qed.
Lemma poles_at i x : poles i (C x)=C (falling i x).
Proof.
  induction i;[reflexivity|]. cbn [poles falling]. now rewrite IHi,ctimes,cminus.
Qed.
Lemma amount_at k x : amount k (C x)=C (poly k x).
Proof.
  induction k;[reflexivity|]. cbn [amount poly]. now rewrite IHk,poles_at,cplus,ctimes.
Qed.

Definition phase i := (-1)^Z.of_nat i.
Definition weight k i := phase i * bits i * Z.of_nat (FlatRoster.bin k i).
Fixpoint part k n z :=
  match n with O=>C 1 | S j=>
    (z-@C (Z.of_nat n))*@part k j z+@C (weight k n)*@poles n z
  end.

Lemma part_form k n : exists a, form n a (part k n).
Proof.
  induction n as [|i [a A]];[exists 1;easy|].
  exists (a+weight k (S i)*1).
  exact (plus_form _ _ _ _ _ (mul_factor i _ _ (Z.of_nat (S i)) A)
           (mul_const _ _ _ _ (poles_form _))).
Qed.
Lemma fac_value n : Z.of_nat (ShortPrice.fac n)=fact n.
Proof. induction n;[easy|]. cbn [ShortPrice.fac fact];rewrite Nat2Z.inj_mul,IHn;easy. Qed.
Lemma product_bin k i : (i<=k)%nat ->
  Z.of_nat (FlatRoster.bin k i)*fact i*fact (k-i)=fact k.
Proof.
  intro I. pose proof (ShortPrice.factorial i (k-i)) as V.
  replace (i+(k-i))%nat with k in V by lia.
  apply (f_equal Z.of_nat) in V. rewrite !Nat2Z.inj_mul,!fac_value in V;exact V.
Qed.

Lemma end_point k i :
  part k i (C (Z.of_nat i))=C (weight k i*fact i).
Proof.
  destruct i.
  - unfold weight. rewrite FlatRoster.left;reflexivity.
  - cbn [part]. rewrite poles_at,fall_eq,FlatRoster.edge. change (Z.of_nat 1) with 1;rewrite Z.mul_1_r.
    rewrite ctimes;ring.
Qed.
Lemma inside k i d :
   part k (i+d)%nat (C (Z.of_nat i))=C (weight k i*fact i*phase d*fact d).
Proof.
  induction d.
  - rewrite Nat.add_0_r,end_point.
    change (C (weight k i*fact i)=C (weight k i*fact i*1*1)).
    now rewrite !Z.mul_1_r.
  - rewrite Nat.add_succ_r. cbn [part]. rewrite poles_at,fall_eq.
    rewrite (FlatRoster.out i (S (i+d)) ltac:(lia)),Nat2Z.inj_0,Z.mul_0_r.
    rewrite IHd. rewrite (Rmul_comm ringE _ (C 0)).
    replace (C 0 *@ C (weight k (S (i+d)))) with (C 0) by ring.
    rewrite <-cminus,<-ctimes.
    rewrite (Radd_comm ringE), (Radd_0_l ringE).
    f_equal. unfold phase. cbn [fact]. rewrite Nat2Z.inj_succ,Nat2Z.inj_succ,
        Z.pow_succ_r,Nat2Z.inj_add by lia. ring.
Qed.

Lemma full i k : (i<=k)%nat -> RowScale.ways i k=OddArithmetic.power i.
Proof.
  intro H;induction H;[apply RowScale.all|].
  cbn [RowScale.ways]. rewrite FlatRoster.out by lia. lia.
Qed.
Lemma sample k i : (i<=k)%nat ->
    part k k (C (Z.of_nat i))=C (phase k)*@amount k (C (Z.of_nat i)).
Proof.
  intro L. pose proof (inside k i (k-i)) as V.
  replace (i+(k-i))%nat with k in V by lia.
  rewrite V,amount_at,poly_eq,full by assumption.
  unfold OddArithmetic.power. rewrite Nat2Z.inj_pow,<-ctimes.
  change (Z.of_nat 2) with 2. f_equal.
  assert (T:phase i*phase (k-i)=phase k).
  { unfold phase. rewrite <-Z.pow_add_r by lia.
    replace (Z.of_nat i+Z.of_nat (k-i)) with (Z.of_nat k) by lia;reflexivity. }
  unfold weight. rewrite <- (product_bin k i L),<-T. unfold bits;ring.
Qed.
Theorem interpolate k z :
    part k k z = C (phase k)*@amount k z.
Proof.
  destruct (part_form k k) as [a A].
  exact (same_values _ _ _ _ _ A (mul_const _ _ _ (phase k) (amount_form k)) (sample k) z).
Qed.
Lemma sign k : layer 0 (C (phase k)).
Proof.
  induction k;[exact simple|].
  assert (N:layer 0 (C (-1))).
  { apply split_layer;rewrite high_c;[apply Z.divide_1_l|].
    intros [u U];change (-1=u*2) in U;lia. }
  replace (phase (S k)) with ((-1)*phase k)
    by (unfold phase;rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;easy).
  rewrite ctimes. exact (product _ _ _ _ N IHk).
Qed.
Lemma read_back k z n : layer n (part k k z) -> layer n (amount k z).
Proof.
  intro H. pose proof (product _ _ _ _ (sign k) H) as P.
  rewrite interpolate, (Rmul_assoc ringE),<-ctimes in P.
  assert (T:phase k*phase k=1).
  { unfold phase;rewrite <-Z.pow_mul_l;change ((1^Z.of_nat k)=1).
    apply Z.pow_1_l;lia. }
  rewrite T,(Rmul_1_l ringE) in P;exact P.
Qed.
