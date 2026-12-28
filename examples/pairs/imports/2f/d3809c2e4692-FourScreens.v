(* Independently replay the early tests on each of the four starts. *)
From Stdlib Require Import Arith Lia Bool List ZArith.
Require Import PolynomialRows EarlyWatch WhyTwo.
Import ListNotations.
Open Scope Z_scope.

Definition safe x := good x && (x mod bits 83=?ref).
Lemma five_ok : safe fifth=true.
Proof. vm_compute;reflexivity. Qed.
Lemma zero_ok : safe zero=true.
Proof. vm_compute;reflexivity. Qed.
Lemma first_ok : safe first=true.
Proof. vm_compute;reflexivity. Qed.
Lemma ref_ok : safe ref=true.
Proof. vm_compute;reflexivity. Qed.
Lemma exact z : 0<=z -> Z.of_nat (Z.to_nat z)=z.
Proof. apply Z2Nat.id. Qed.

Lemma from_raw s x : Z.of_nat s=x -> safe x=true ->
  paths s /\ ~(Z.of_nat s mod bits 74=7699581298329487665199 /\
        Z.of_nat s mod bits 77<>7699581298329487665199) /\ Z.of_nat s mod bits 83=ref.
Proof.
  intros <- S0. unfold safe in S0. rewrite andb_true_iff,Z.eqb_eq in S0.
  destruct S0 as [P V]. destruct (accepted s P) as [A B]. auto.
Qed.

Lemma dist n x : Z.of_nat (n mod 2^x)=Z.of_nat n mod bits x.
Proof. rewrite Nat2Z.inj_mod,Nat2Z.inj_pow. reflexivity. Qed.
Theorem stays a b c d s : Z.of_nat a=ref -> Z.of_nat b=zero ->
   Z.of_nat c=first -> Z.of_nat d=fifth -> four a b c d s ->
   (paths s /\ ~((s mod 2^74)%nat=Z.to_nat 7699581298329487665199 /\
        (s mod 2^77)%nat<>Z.to_nat 7699581298329487665199)) /\ (s mod 2^83)%nat=a.
Proof.
  intros A B C D E.
  assert (F:safe (Z.of_nat s)=true).
  { destruct E as [->|[->|[->| ->]]].
    - rewrite A;exact ref_ok.
    - rewrite B;exact zero_ok.
    - rewrite C;exact first_ok.
    - rewrite D;exact five_ok. }
  destruct (from_raw _ _ eq_refl F) as [W [N M]].
  split;[split;[exact W|]|apply Nat2Z.inj;now rewrite dist,A].
  intros [U V];apply N. split.
  - apply (f_equal Z.of_nat) in U. rewrite dist,Z2Nat.id in U by discriminate;exact U.
  - intro R. apply V,Nat2Z.inj. now rewrite dist,Z2Nat.id by discriminate.
Qed.

Lemma gap c d : Z.of_nat c=first -> Z.of_nat d=fifth ->
    d=(c+2^138)%nat /\ (c mod 2^138=d mod 2^138)%nat.
Proof.
  intros C D. split;apply Nat2Z.inj.
  - rewrite Nat2Z.inj_add,Nat2Z.inj_pow,C,D;vm_compute;reflexivity.
  - rewrite !dist,C,D;vm_compute;reflexivity.
Qed.

Fixpoint no_repeat (xs:list nat) :=
 match xs with []=>true | x::ys=> negb (existsb (Nat.eqb x) ys) && no_repeat ys end.
Lemma check_no_repeat xs : no_repeat xs=true -> NoDup xs.
Proof.
  induction xs as [|x ys I];intro C;[constructor|].
  cbn [no_repeat] in C. apply andb_true_iff in C as [A B]. constructor;[|apply I,B].
  intro D;apply negb_true_iff in A.
  assert (T:existsb (Nat.eqb x) ys=true) by (apply existsb_exists;exists x;split;[exact D|apply Nat.eqb_refl]).
  congruence.
Qed.
Theorem distinct : NoDup marks.
Proof. apply check_no_repeat;vm_compute;reflexivity. Qed.
