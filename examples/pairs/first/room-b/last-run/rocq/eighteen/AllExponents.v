From Stdlib Require Import ZArith Lia List Bool Arith MSets.MSetPositive.
Require FlatRoster DeeperRows RowScale.
Import ListNotations.
Require Import ResidueRow TurnsScreen LiftLabels LabelProgram.
Local Open Scope nat_scope.
Definition original r := r<=16 \/ r=32.
Definition observed m b :=
  exists n,forall q,D.prime q -> 16<q -> 2^m mod q=1 mod q ->
    R.ways n 16 mod q=2^b mod q.
Definition tight m := forall b, observed m b -> original (b mod m).
Definition seed r := if r=?32 then 33 else r.

Lemma cast_div a b : Nat.divide a b <-> (Z.of_nat a|Z.of_nat b)%Z.
Proof.
  split.
  - intros [x e];exists (Z.of_nat x);rewrite e,Nat2Z.inj_mul;easy.
  - intros [x e]. destruct (Nat.eq_dec a 0) as [->|u].
    + exists 0;nia.
    + assert ((0<=x)%Z) by nia. exists (Z.to_nat x).
      apply Nat2Z.inj;rewrite Nat2Z.inj_mul,Z2Nat.id by lia;easy.
Qed.
Lemma cast_lcm a b : Z.of_nat (Nat.lcm a b)=Z.lcm (Z.of_nat a) (Z.of_nat b).
Proof.
  apply Z.divide_antisym_nonneg;[lia|apply Z.lcm_nonneg| |].
  - set (d:=Z.lcm (Z.of_nat a) (Z.of_nat b)).
    assert (e:Z.of_nat (Z.to_nat d)=d) by (apply Z2Nat.id,Z.lcm_nonneg).
    rewrite <-e,<-cast_div.
    apply Nat.lcm_least;rewrite cast_div,e;[apply Z.divide_lcm_l|apply Z.divide_lcm_r].
  - apply Z.lcm_least;rewrite <-cast_div;[apply Nat.divide_lcm_l|apply Nat.divide_lcm_r].
Qed.
Fixpoint zCommon k := match k with
  | O=>1%Z
  | S j=>Z.lcm (zCommon j) (Z.of_nat k) end.
Theorem cast_common k : Z.of_nat (R.common k)=zCommon k.
Proof. induction k;[easy|cbn [R.common zCommon];rewrite cast_lcm,IHk;easy]. Qed.
Theorem exactPeriods :
    Z.of_nat (R.common 16)=base /\ Z.of_nat (R.common 32)=middle /\ Z.of_nat (R.common 100)=full.
Proof. rewrite !cast_common;vm_compute;repeat split. Qed.

Lemma observes m b : observed m b -> seen (Z.of_nat m) (Z.of_nat b).
Proof.
  intros [n check];exists n. intros p pr hi loop.
  unfold wraps in loop. change (Z.of_nat 2^Z.of_nat m mod Z.of_nat p=Z.of_nat 1)%Z in loop.
  rewrite <-Nat2Z.inj_pow,<-Nat2Z.inj_mod in loop. apply Nat2Z.inj in loop.
  assert (l:2^m mod p=1 mod p) by (rewrite (Nat.mod_small 1 p) by lia;easy).
  specialize (check p pr hi l). unfold val. rewrite <- Nat2Z.inj_mod,check,Nat2Z.inj_mod,Nat2Z.inj_pow.
  reflexivity.
Qed.
Lemma fare b : In (Z.of_nat b) labels -> original b.
Proof. unfold original;cbn [labels In];intuition lia. Qed.

Theorem into_natural m z (e:Z.of_nat m=z) (h:covers z labels) : tight m.
Proof.
  intros b obs. apply fare;rewrite Nat2Z.inj_mod,e.
  apply (proj2 h);[lia|rewrite <-e;apply observes;easy].
Qed.
Theorem certified : tight (R.common 16) /\ tight (R.common 32) /\ tight (R.common 100).
Proof.
  destruct exactPeriods as [a [b c]].
  exact (conj (into_natural _ _ a first_pass)
    (conj (into_natural _ _ b middle_pass) (into_natural _ _ c full_pass))).
Qed.

Lemma saturated n k : n<=k -> R.ways n k=2^n.
Proof.
  intro h;induction h as [|k le ih];[apply R.all|].
  cbn [R.ways]. rewrite F.out by lia. rewrite Nat.add_0_r;easy.
Qed.
Lemma half k : R.ways (2*k+1) k=2^(2*k).
Proof.
  pose proof (R.complement (2*k+1) k k ltac:(lia)) as E.
  unfold OddArithmetic.power in E. rewrite Nat.pow_add_r,Nat.pow_1_r in E;lia.
Qed.
Lemma at_seed r : original r -> R.ways (seed r) 16=2^r.
Proof.
  intros [h| ->];unfold seed.
  - rewrite (proj2 (Nat.eqb_neq r 32) ltac:(lia)). apply saturated;easy.
  - exact (half 16).
Qed.
Lemma actual n b m : R.ways n 16=2^b -> observed m b.
Proof. intro E;exists n;intros;now rewrite E. Qed.
Lemma visible m b (size:32<m) : original (b mod m) -> observed m b.
Proof.
  intro valid;exists (seed (b mod m)).
  intros q pr lo cycle. rewrite at_seed by easy.
  apply Nat2Z.inj. rewrite !Nat2Z.inj_mod,!Nat2Z.inj_pow,!Nat2Z.inj_mod.
  symmetry. apply shifted;[lia|lia|lia|].
  unfold wraps. rewrite (Nat.mod_small 1 q) in cycle by lia.
  apply (f_equal Z.of_nat) in cycle. rewrite Nat2Z.inj_mod,Nat2Z.inj_pow in cycle;easy.
Qed.
Theorem exact_residues m r (t:tight m) (size:32<m) :
    (exists n b,R.ways n 16=2^b /\ b mod m=r) <-> original r.
Proof.
  split.
  - intros [n [b [hit <-]]];exact (t b (actual n b m hit)).
  - intro h. exists (seed r),r;split;[apply at_seed;easy|apply Nat.mod_small;unfold original in h;lia].
Qed.
