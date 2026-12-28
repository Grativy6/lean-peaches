(* Multiples of six give exact input digits for every output.
   Work with 1-based slots u, whose physical run count is 6u. *)
From Stdlib Require Import List Arith ZArith Lia.
Require Import PolynomialRows OddCarry HistoryLift.
Require RowScale.
Open Scope Z_scope.

Definition meter u := RowScale.ways (6*u) 3.
Definition size6 d := 6^Z.of_nat d.
Definition image x := 36*x*x*x+5*x+1.

Lemma cubic n :
   6*Z.of_nat (RowScale.ways n 3)=Z.of_nat n*Z.of_nat n*Z.of_nat n+5*Z.of_nat n+6.
Proof.
  change 6 with (fact 3) at 1.
  rewrite <-poly_eq. cbn [poly falling].
  change (Z.of_nat 0) with 0. change (Z.of_nat 1) with 1.
  change (Z.of_nat 2) with 2. change (Z.of_nat 3) with 3. ring.
Qed.
Lemma evaluate n : Z.of_nat (meter n)=image (Z.of_nat n).
Proof.
  pose proof (cubic (6*n)) as H. rewrite (Nat2Z.inj_mul 6 n) in H.
  change (Z.of_nat 6) with 6 in H. unfold meter,image;nia.
Qed.
Lemma six_pos d : 0<size6 d.
Proof. apply Z.pow_pos_nonneg;lia. Qed.
Lemma six_next d : size6 (S d)=6*size6 d.
Proof. unfold size6. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. reflexivity. Qed.

Lemma preserve d x y :
    (size6 d|image x-image y) <-> (size6 d|x-y).
Proof.
  set (a:=6*(x*x+x*y+y*y)).
  replace (image x-image y) with ((5+a*6)*(x-y)) by (unfold image,a;ring).
  split.
  - intro H. apply (Z.gauss _ _ _ H).
    apply Z.coprime_pow_l;[lia|]. unfold Z.coprime.
    rewrite Z.gcd_add_mult_diag_r;reflexivity.
  - apply Z.divide_mul_r.
Qed.
Lemma residue6 d n m :
   ((n mod 6^d=m mod 6^d)%nat) <-> (size6 d|Z.of_nat n-Z.of_nat m).
Proof.
  split.
  - intro H. apply (f_equal Z.of_nat) in H. rewrite !Nat2Z.inj_mod,Nat2Z.inj_pow in H.
    apply mod_diff;[pose proof (six_pos d);lia|exact H].
  - intro H. apply agree;[pose proof (Nat.pow_nonzero 6 d ltac:(lia));lia|].
    rewrite Nat2Z.inj_pow. exact H.
Qed.
Theorem same6 d n m :
   (meter n mod 6^d=meter m mod 6^d <-> n mod 6^d=m mod 6^d)%nat.
Proof. rewrite !residue6,!evaluate. apply preserve. Qed.

Open Scope nat_scope.
Definition exact_at r d := forall i j,
    (RowScale.ways (r*i) 3 mod 6^d=RowScale.ways (r*j) 3 mod 6^d
      <-> i mod 6^d=j mod 6^d).
Definition pattern r := exists a,r=6*a /\ (a mod 6=1 \/ a mod 6=5).

Lemma reduce_slot a d i j :
  (RowScale.ways (6*a*i) 3 mod 6^d=RowScale.ways (6*a*j) 3 mod 6^d
    <-> (a*i) mod 6^d=(a*j) mod 6^d).
Proof. rewrite <- !Nat.mul_assoc. apply same6. Qed.

Lemma first_necessary r : exact_at r 1 -> pattern r.
Proof.
  intro H. pose proof (proj2 (H 6 0) eq_refl) as A.
  rewrite Nat.mul_0_r,Nat.mul_comm in A.
  change (meter r mod 6^1=meter 0 mod 6^1) in A.
  apply (proj1 (same6 1 r 0)) in A. change (r mod 6=0) in A.
  apply Nat.Lcm0.mod_divide in A. destruct A as [a A].
  rewrite Nat.mul_comm in A. subst r. exists a. split;auto.
  assert (N:forall i, i mod 6<>0 -> (a*i) mod 6<>0).
  { intros i X Y. apply X. change (i mod 6^1=0 mod 6^1).
    apply (proj1 (H i 0)). apply (proj2 (reduce_slot a 1 i 0)). now rewrite Nat.mul_0_r. }
  pose proof (N 2 ltac:(discriminate)) as T.
  pose proof (N 3 ltac:(discriminate)) as U.
  rewrite Nat.Div0.mul_mod in T,U by lia.
  change ((a mod 6*2) mod 6<>0) in T. change ((a mod 6*3) mod 6<>0) in U.
  pose proof (Nat.mod_upper_bound a 6 ltac:(lia)).
  remember (a mod 6) as z.
  destruct z as [|[|[|[|[|[|z]]]]]];try lia;try (exfalso;apply U;reflexivity);try (exfalso;apply T;reflexivity).
Qed.
Lemma all_precisions r : pattern r -> forall d,exact_at r d.
Proof.
  intros [a [-> G]] d i j. rewrite reduce_slot,!residue6,!Nat2Z.inj_mul,<-Z.mul_sub_distr_l.
  assert (C:Z.coprime 6 (Z.of_nat a)).
  { unfold Z.coprime. rewrite <-Z.gcd_mod by lia.
    change (Z.gcd (Z.of_nat a mod Z.of_nat 6) (Z.of_nat 6)=1)%Z.
    rewrite <-Nat2Z.inj_mod. destruct G as [E|E];rewrite E;reflexivity. }
  split;[intro X;apply (Z.gauss _ _ _ X);apply Z.coprime_pow_l;[lia|exact C]|apply Z.divide_mul_r].
Qed.
