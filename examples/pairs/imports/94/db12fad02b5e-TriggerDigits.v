(* Room A with Room B's #008 import chain. Use the recursive
   prime-digit lemma from FlatRoster at p=2. *)
From Stdlib Require Import Arith PeanoNat ZArith Lia.
Require Import PublicCounter ShiftedRow TwinLag OddSpacing.
Require FlatRoster DeeperRows RowScale.

Definition digit n j := (n / pow j) mod 2.
Definition contains n k := forall j,digit k j<=digit n j.
Lemma bit_step n j : digit n (S j)=digit (n/2) j.
Proof. unfold digit,pow. now rewrite Nat.Div0.div_div. Qed.

Lemma split n k : contains n k <-> k mod 2<=n mod 2 /\ contains (n/2) (k/2).
Proof.
  split.
  - intro H. split.
    + specialize (H 0). unfold digit in H. change (pow 0) with 1 in H. now rewrite !Nat.div_1_r in H.
    + intro j. rewrite <-!bit_step. apply H.
  - intros [E H] [|j].
    + unfold digit. change (pow 0) with 1. now rewrite !Nat.div_1_r.
    + rewrite !bit_step. apply H.
Qed.

Lemma low_cases u v : u<2 -> v<2 -> (FlatRoster.bin u v mod 2=0 <-> u<v).
Proof.
  destruct u as [|[|u]],v as [|[|v]];intros;try lia;vm_compute;lia.
Qed.

Lemma choose_step n k : FlatRoster.bin n k mod 2=1 <->
   k mod 2<=n mod 2 /\ FlatRoster.bin (n/2) (k/2) mod 2=1.
Proof.
  pose proof (Nat.mod_upper_bound k 2 ltac:(lia)) as K.
  pose proof (Nat.mod_upper_bound n 2 ltac:(lia)) as N.
  pose proof (FlatRoster.digit 2 n (k/2) (k mod 2) DeeperRows.prime2 K) as D.
  replace (k/2*2+k mod 2) with k in D by (pose proof (Nat.div_mod k 2 ltac:(lia));lia).
  rewrite <- !Nat.Lcm0.mod_divide, (low_cases _ _ N K) in D.
  pose proof (Nat.mod_upper_bound (FlatRoster.bin n k) 2 ltac:(lia)).
  pose proof (Nat.mod_upper_bound (FlatRoster.bin (n/2) (k/2)) 2 ltac:(lia)). lia.
Qed.

Lemma binomial n k : FlatRoster.bin n k mod 2=1 <-> contains n k.
Proof.
  revert n. induction k as [k ih] using lt_wf_ind. intro n.
  destruct (Nat.eq_dec k 0) as [->|K].
  - rewrite FlatRoster.left. split;[|intros;reflexivity].
    intros _ j. unfold digit. rewrite Nat.Div0.div_0_l. apply Nat.le_0_l.
  - rewrite choose_step,split,ih by (apply Nat.div_lt;lia). reflexivity.
Qed.

Lemma last n k : RowScale.ways (S n) k mod 2=FlatRoster.bin n k mod 2.
Proof.
  destruct k as [|k];[rewrite FlatRoster.left;reflexivity|].
  rewrite RowScale.legal. cbn [RowScale.ways].
  replace (RowScale.ways n k+(RowScale.ways n k+FlatRoster.bin n (S k)))
    with (FlatRoster.bin n (S k)+RowScale.ways n k*2) by lia.
  now rewrite Nat.Div0.mod_add.
Qed.

Theorem marker_iff m k n (L:block m<=k) :
   (marker m k n mod 2=1)%Z <-> contains (n+pow m-1) (k-block m).
Proof.
  unfold marker. replace (S k-block m) with (S (k-block m)) by lia. rewrite read_row.
  change 2%Z with (Z.of_nat 2). rewrite <-Nat2Z.inj_mod,<-binomial,<-last.
  replace (S (n+pow m-1)) with (n+pow m) by (pose proof (power m);lia). lia.
Qed.

Theorem flips m a n k t u (lo:block m<=k) (hi:k<2*block m) :
   ~fits k n (space m a u) t (2*a+3) <->
    2<=t mod 4 /\ contains (n+pow m-1) (k-block m).
Proof.
  rewrite (same_iff _ _ _ _ _ _ hi),<-(marker_iff _ _ _ lo).
  pose proof (Z.mod_pos_bound (marker m k n) 2 ltac:(lia)). lia.
Qed.
