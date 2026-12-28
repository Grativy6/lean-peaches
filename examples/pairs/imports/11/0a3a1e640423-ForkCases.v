From Stdlib Require Import ZArith Arith Lia List Ring.
Require Import PolynomialRows SplitRows ScanWidth MixedTail
    ForkModel Minima ForkTail CheckFork.
Import ListNotations.
Open Scope Z_scope.

Definition B := 26496745749838.
Definition A := 52993491499677.
Definition R := 193730979855005.
Definition stride := 70368744177664.
Definition row t := B+stride*t.
Definition parent k := full k A 47.
Definition left k := full k A 48.
Definition right k := full k R 48.
Definition ok b a d v live :=
  (94<=?b) && (0<=?a) && (a<?bits d) && (94<?a) &&
  Nat.leb (v+d) (fee a d 95+94) && Nat.leb (S v) (fee a d 95+47) &&
  safe a d 48 47 94 && test b a d 94 v live.

Definition test_class j :=
  let b:=row j in
    ok b A 47 140 true &&
    if Z.even j then ok b A 48 141 true && ok b R 48 140 false
    else ok b A 48 140 false && ok b R 48 141 true.
Lemma checked : forallb test_class [0;1;2;3]=true.
Proof. vm_compute; reflexivity. Qed.

Lemma rem_end k b : Z.of_nat k mod bits 48=b ->
    exists n, Z.of_nat n=b /\ ending k n 48.
Proof.
  intro E. exists (k mod 2^48)%nat. split.
  - rewrite <-E,Nat2Z.inj_mod,Nat2Z.inj_pow. reflexivity.
  - exists (k/2^48)%nat. rewrite Nat.mul_comm,Nat.add_comm. apply Nat.div_mod_eq.
Qed.
Lemma read k b a d v live :
    Z.of_nat k mod bits 48=b -> ok b a d v live=true ->
    degree (full k a d) (samples k a d+if live then 1 else 0)%nat.
Proof.
  intros H V. destruct (rem_end _ _ H) as [n [<- E]].
  unfold ok in V. rewrite !Bool.andb_true_iff,!Z.leb_le,!Z.ltb_lt,!Nat.leb_le in V.
  destruct V as [[[[[[[K Y] L] D] Q] J] M] T].
  apply (certificate k n a d 48 47 94 v live);auto;lia.
Qed.

Lemma stamp k t : Z.of_nat k=row t -> 0<=t ->
  Z.of_nat k mod bits 48=row (t mod 4).
Proof.
  intros E T. rewrite E. unfold row,stride,B.
  change (bits 48) with 281474976710656.
  pose proof (Z.div_mod t 4 ltac:(lia)) as D. pose proof (Z.mod_pos_bound t 4 ltac:(lia)).
  replace (26496745749838+70368744177664*t) with
    (26496745749838+70368744177664*(t mod 4)+(t/4)*281474976710656) by lia.
  rewrite Z.mod_add,Z.mod_small by lia. easy.
Qed.

Theorem layers k t : Z.of_nat k=row t -> 0<=t ->
  degree (parent k) (samples k A 47+1) /\
  degree (left k) (samples k A 48+if Z.even t then 1 else 0) /\
  degree (right k) (samples k R 48+if Z.even t then 0 else 1).
Proof.
  intros E T. pose proof (stamp k t E T) as H. pose proof checked as C.
  assert (U:In (t mod 4) [0;1;2;3]).
  { pose proof (Z.mod_pos_bound t 4 ltac:(lia)). cbn. lia. }
  apply forallb_forall with (x:=t mod 4) in C;[|assumption].
  unfold test_class in C. apply Bool.andb_true_iff in C as [P D].
  assert (V:Z.even (t mod 4)=Z.even t).
  { apply Bool.eq_true_iff_eq. rewrite !Z.even_spec. unfold Z.Even.
    pose proof (Z.div_mod t 4 ltac:(lia)). split;intros [m M];[exists (m+2*(t/4))|exists (m-2*(t/4))];lia. }
  rewrite V in D. split;[exact (read _ _ _ _ _ _ H P)|].
  destruct (Z.even t);apply Bool.andb_true_iff in D as [L F];split;
    [exact (read _ _ _ _ _ _ H L)|exact (read _ _ _ _ _ _ H F)|
     exact (read _ _ _ _ _ _ H L)|exact (read _ _ _ _ _ _ H F)].
Qed.
