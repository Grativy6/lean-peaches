From Stdlib Require Import List ZArith Arith Lia.
Require Import PolynomialRows SplitRows SixBits.
Require RowScale OddArithmetic.
Import ListNotations.
Open Scope Z_scope.

Lemma bounds a : (a<64)%nat ->
   (bits (level a) | val (witness a) 18) /\
   (level a=6%nat \/ ~(bits (S (level a)) | val a 18) /\
                     (bits (S (level a)) | delta a)).
Proof.
  intro A. pose proof table as T. apply forallb_forall with (x:=a) in T;[|apply in_seq;lia].
  unfold guard in T. unfold delta.
  rewrite !counted,!Bool.andb_true_iff,Bool.orb_true_iff,Bool.andb_true_iff,Bool.negb_true_iff,
    Nat.eqb_eq,!Z.eqb_eq,Z.eqb_neq,!Z.mod_divide in T by apply nonzero. exact T.
Qed.

Lemma bridge d n : Nat.divide (OddArithmetic.power d) (RowScale.ways n 18) <->
   (bits d | val n 18).
Proof.
  rewrite <-Nat.Lcm0.mod_divide,<-Z.mod_divide by apply nonzero.
  rewrite <-Nat2Z.inj_iff,Nat2Z.inj_mod. unfold OddArithmetic.power.
  rewrite Nat2Z.inj_pow. reflexivity.
Qed.
Lemma high a d n : (d<=6)%nat -> (n mod 64=a)%nat ->
   Nat.divide (OddArithmetic.power d) (RowScale.ways n 18) -> (d<=level a)%nat.
Proof.
  intros D E H. apply bridge in H.
  assert (A:(a<64)%nat) by (rewrite <-E;apply Nat.mod_upper_bound;lia).
  destruct (le_dec d (level a));[easy|].
  destruct (proj2 (bounds a A)) as [K|[K G]];[lia|].
  pose proof (affine a (n/64)%nat) as T.
  replace (a+64*(n/64))%nat with n in T by (pose proof (Nat.div_mod_eq n 64);lia).
  apply (lower (S (level a)) d) in H;[|lia].
  change (bits 6 | val n 18 - (val a 18 + Z.of_nat (n/64)*delta a)) in T.
  apply (lower (S (level a)) 6) in T;[|lia].
  exfalso. apply K.
  destruct H as [u U],G as [v V],T as [w W].
  exists (u-w-Z.of_nat (n/64)*v). nia.
Qed.
Local Close Scope Z_scope.

Lemma late a d b : a<64 -> d<=level a -> d<=6 ->
  exists n, b<n /\ n mod 64=a /\ Nat.divide (OddArithmetic.power d) (RowScale.ways n 18).
Proof.
  intros A K D. set (t:=64*(b+1)).
  exists (witness a+64*t). split;[unfold t;lia|]. split.
  - rewrite (Nat.mul_comm 64 t),Nat.Div0.mod_add. unfold witness.
    rewrite (Nat.mul_comm 64 _),Nat.Div0.mod_add,Nat.mod_small;auto.
  - apply bridge. pose proof (lower _ _ _ K (proj1 (bounds a A))) as H.
    pose proof (affine (witness a) t) as F.
    assert (M:(bits d | 64)%Z) by (apply (raise_bits d 6 D)).
    assert (P:(bits d | Z.of_nat t*delta (witness a))%Z).
    { unfold t. rewrite Nat2Z.inj_mul. apply Z.divide_mul_l,Z.divide_mul_l. exact M. }
    destruct (Z.divide_trans _ _ _ M F) as [u U].
    destruct (Z.divide_add_r _ _ _ H P) as [v V].
    exists (u+v)%Z. nia.
Qed.
Definition possible d a := exists n, n mod 64=a /\
    Nat.divide (OddArithmetic.power d) (RowScale.ways n 18).
Theorem possible_iff d a : d<=6 -> (possible d a <-> a<64 /\ d<=level a).
Proof.
  intro D. split.
  - intros [n [E H]]. split;[rewrite <-E;apply Nat.mod_upper_bound;lia|exact (high _ _ _ D E H)].
  - intros [A K]. destruct (late a d 0 A K D) as [n [_ J]]. exists n;auto.
Qed.
Definition samples d := filter (fun a => Nat.leb d (level a)) (seq 0 64).
Definition population d := length (samples d).
Lemma counts : map population (seq 0 7)=[64;48;32;24;20;18;17].
Proof. vm_compute;reflexivity. Qed.
Lemma cut d : d<=6 -> (population d<=18 <-> 5<=d).
Proof.
  intro D. do 7 (destruct d as [|d];[vm_compute;lia|]). lia.
Qed.

Definition scarce b d c := forall s:list nat, NoDup s ->
    (forall a, In a s -> exists n, b<n /\ n mod 64=a /\
      Nat.divide (OddArithmetic.power d) (RowScale.ways n 18)) -> length s<=c.
Theorem exact_count b d c : d<=6 -> (scarce b d c <-> population d<=c).
Proof.
  intro D. assert (P:forall a, In a (samples d) <-> a<64 /\ d<=level a).
  { intro a. unfold samples. rewrite filter_In,Nat.leb_le,in_seq. lia. }
  split.
  - intro H. apply H. apply NoDup_filter,seq_NoDup.
    intros a A. apply P in A as [L K]. exact (late a d b L K D).
  - intros U s N H. apply Nat.le_trans with (population d);[|exact U].
    apply NoDup_incl_length;[auto|]. intros a A. apply P,possible_iff;[auto|].
    destruct (H a A) as [n [_ T]]. exists n;exact T.
Qed.
Theorem threshold b d : scarce b d 18 <-> 5<=d.
Proof.
  destruct (le_dec d 6) as [D|D].
  - rewrite (exact_count b d 18 D). exact (cut d D).
  - split;[lia|]. intros _ s N H.
    apply (proj2 (exact_count b 5 18 ltac:(lia)) (proj2 (cut 5 ltac:(lia)) ltac:(lia)) s N).
    intros a A. destruct (H a A) as [n [L [R P]]]. exists n. split;[auto|]. split;[auto|].
    apply bridge. apply bridge in P. apply (lower 5 d _ ltac:(lia) P).
Qed.
