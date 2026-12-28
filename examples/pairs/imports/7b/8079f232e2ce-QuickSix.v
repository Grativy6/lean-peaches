(* Shortest compatible histories among the rows 6u. The smallest new
   positive digit is used, so the displacement may equal a full period. *)
From Stdlib Require Import Arith ZArith Lia.
Require Import SixGrid OddCarry HistoryLift.
Require RowScale.
Open Scope Z_scope.

Definition bump n d y :=
  Z.to_nat ((((image (Z.of_nat n)-Z.of_nat y)/size6 d-1) mod 6)+1).
Definition jump n d y := (n+bump n d y*6^d)%nat.
Fixpoint route (y d:nat) : nat :=
  match d with O=>1%nat | S i=>jump (route y i) i y end.
Lemma positive_bump n d y : (1<=bump n d y<=6)%nat.
Proof.
  unfold bump. pose proof (Z.mod_pos_bound
   ((image (Z.of_nat n)-Z.of_nat y)/size6 d-1) 6 ltac:(lia));lia.
Qed.
Lemma carries n d y : (meter n mod 6^d=y mod 6^d)%nat ->
    (meter (jump n d y) mod 6^(S d)=y mod 6^(S d))%nat.
Proof.
  rewrite !residue6,!evaluate. intros [r R].
  set (c:=Z.of_nat (bump n d y)).
  assert (C:(6|r-c)).
  { unfold c,bump. rewrite R,Z.div_mul by (pose proof (six_pos d);lia).
    pose proof (Z.mod_pos_bound (r-1) 6 ltac:(lia)). rewrite Z2Nat.id by lia.
    exists ((r-1)/6). pose proof (Z.div_mod (r-1) 6 ltac:(lia));lia. }
  destruct C as [e E].
  unfold jump. rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Nat2Z.inj_pow.
  rewrite six_next.
  change (6*size6 d | image (Z.of_nat n+c*size6 d)-Z.of_nat y).
  set (u:=Z.of_nat n) in *. set (v:=u+c*size6 d).
  replace (image v-Z.of_nat y) with
     (image u-Z.of_nat y + (v-u)*(5+36*(v*v+v*u+u*u))) by (unfold image;ring).
  rewrite R. replace (v-u) with (c*size6 d) by (unfold v;ring).
  replace r with (c+e*6) by lia. exists (e+c+6*c*(v*v+v*u+u*u)). ring.
Qed.

Open Scope nat_scope.
Lemma arrives y d : meter (route y d) mod 6^d=y mod 6^d.
Proof.
  induction d;[apply residue6;apply Z.divide_1_l|exact (carries _ _ _ IHd)].
Qed.
Lemma pace y d : route y d < route y (S d) <= route y d + 6^(S d).
Proof.
  cbn [route]. unfold jump. pose proof (positive_bump (route y d) d y).
  pose proof (Nat.pow_nonzero 6 d ltac:(lia)). rewrite Nat.pow_succ_r' by lia. nia.
Qed.

Definition admissible y f :=
   0<f 0 /\ (forall i,f i<f (S i)) /\ (forall d,meter (f d) mod 6^d=y mod 6^d).

Lemma works y : admissible y (route y).
Proof. split;[apply Nat.lt_0_succ|]. split;[intro i;apply pace|apply arrives]. Qed.

Lemma order f : (forall d,f d<f (S d)) -> forall d j, d<j -> f d<f j.
Proof.
  intros H d j L. induction L;[apply H|]. eapply Nat.lt_trans;[exact IHL|apply H].
Qed.
Lemma keep_digits y f d j : admissible y f -> d<=j -> f j mod 6^d=f d mod 6^d.
Proof.
  intros [_ [_ H]] D. apply (proj1 (same6 d _ _)).
  rewrite (H d). apply residue6.
  eapply Z.divide_trans;[exact (nested_power 6 d j D)|].
  apply residue6,H.
Qed.

Lemma closest b x z d : b<x<=b+6^d -> b<z ->
     z mod 6^d=x mod 6^d -> x<=z.
Proof.
  intros X Z R. apply residue6 in R. destruct R as [a A].
  pose proof (six_pos d) as P.
  assert (M:Z.of_nat (6^d)=size6 d) by (rewrite Nat2Z.inj_pow;reflexivity).
  destruct (Z_lt_ge_dec a 0);nia.
Qed.
Theorem smallest y f : admissible y f -> forall d,route y d<=f d.
Proof.
  intros [B [L A]] d;induction d;[exact B|].
  apply (closest _ _ _ _ (pace y d));[specialize(L d);lia|].
  apply (proj1 (same6 _ _ _)). rewrite A,arrives;reflexivity.
Qed.

Fixpoint roof d := match d with O=>1 | S i=>roof i+6^(S i) end.
Lemma roof_exact d : 5*roof d+1=6*6^d.
Proof.
  induction d;[reflexivity|]. cbn [roof]. rewrite Nat.pow_succ_r';lia.
Qed.
Lemma capped y d : route y d<=roof d.
Proof.
  induction d;[reflexivity|]. pose proof (pace y d). change (route y (S d)<=roof d+6^(S d)). lia.
Qed.

Lemma worst y f d : admissible y f -> f d mod 6^d=roof d mod 6^d -> roof d<=f d.
Proof.
  intro H;induction d;intro A;[exact (proj1 H)|].
  assert (W:f d mod 6^d=roof d mod 6^d).
  { rewrite <- (keep_digits y f d (S d) H ltac:(lia)). apply residue6.
    apply residue6 in A. cbn [roof] in A. rewrite Nat2Z.inj_add,Nat2Z.inj_pow in A.
    replace (Z.of_nat (f (S d))-Z.of_nat (roof d))%Z with
       ((Z.of_nat (f (S d))-(Z.of_nat (roof d)+size6 (S d)))+size6 (S d))%Z by ring.
    apply Z.divide_add_r.
    - eapply Z.divide_trans;[apply (nested_power 6 d (S d));lia|exact A].
    - apply nested_power;lia. }
  apply (closest (roof d) _ _ (S d));[|specialize (IHd W);pose proof (proj1 (proj2 H) d);lia|exact A].
  cbn [roof]. pose proof (Nat.pow_nonzero 6 (S d) ltac:(lia));lia.
Qed.
Lemma worst_target d f : admissible (meter (roof d)) f -> 6*6^d<=5*f d+1.
Proof.
  intro H. pose proof (worst _ _ d H (proj1 (same6 d _ _) (proj2 (proj2 H) d))).
  pose proof (roof_exact d);lia.
Qed.

Require ShortPrice NoLongRun.
Lemma direct b f : admissible (2^b) f -> history 6 3 b (fun i=>6*f i).
Proof.
  intro H. destruct H as [A [S0 W]].
  split.
  - intro d. destruct d;[lia|]. pose proof (S0 d);lia.
  - split.
    + intros d j J. pose proof (order f S0 _ _ J);lia.
    + split;[|exact W]. intros d j L.
      apply residue6. rewrite !Nat2Z.inj_mul,<-Z.mul_sub_distr_l.
      apply Z.divide_mul_r,residue6. exact (keep_digits _ _ _ _ (conj A (conj S0 W)) L).
Qed.
Lemma not512 : ~NoLongRun.realized 3 9.
Proof.
  intros [n [_ E]].
  assert (L:RowScale.ways 14 3<2^9) by (apply Nat.ltb_lt;vm_compute;reflexivity).
  assert (R:2^9<RowScale.ways 15 3) by (apply Nat.ltb_lt;vm_compute;reflexivity).
  destruct (le_dec n 14);[pose proof (ShortPrice.grows n 14 3 ltac:(lia))|
     pose proof (ShortPrice.grows 15 n 3 ltac:(lia))];lia.
Qed.
Lemma sample512 : route 512 1=5 /\ route 512 2=23 /\ route 512 3=239.
Proof. vm_compute;auto. Qed.
