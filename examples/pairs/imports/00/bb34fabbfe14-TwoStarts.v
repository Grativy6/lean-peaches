From Stdlib Require Import Arith ZArith PeanoNat List Bool Lia.
Require Import PriceKit Roster.
Require BinaryRows.
Import ListNotations.

Definition splits (n:nat) :=
  n<span 14 11 /\ shows 14 11 0 n /\
  ~(shows 14 12 0 n <-> shows 14 12 0 (span 14 11+n)).

Lemma direct n : In (Z.of_nat n) (filter (mixed 14 11) (base 14 11)) <-> splits n.
Proof.
  rewrite filter_In,(base_at 14 11 ltac:(lia)).
  assert (A:(exists j, Z.of_nat n=Z.of_nat j /\ j<span 14 11 /\ shows 14 11 0 j) <->
    n<span 14 11 /\ shows 14 11 0 n).
  { split;[intros (j&E&H);apply Nat2Z.inj in E;now subst|intros;now exists n]. }
  rewrite A. unfold mixed,splits. rewrite BinaryRows.period_nat.
  change (ShiftedRow.span_at 14 11) with (span 14 11).
  rewrite <-Nat2Z.inj_add,(Nat.add_comm n),<- (reads_at 14 12 0 n),
    <- (reads_at 14 12 0 (span 14 11+n)).
  destruct (reads 14 12 0 (Z.of_nat n)),(reads 14 12 0 (Z.of_nat (span 14 11+n)));
    cbn [xorb]; intuition discriminate.
Qed.

Lemma samples :
    filter (mixed 14 11) (base 14 11)=[10248%Z;13319%Z].
Proof. vm_compute;reflexivity. Qed.

Theorem addresses n : splits n <-> n=10*1024+8 \/ n=13*1024+7.
Proof.
  rewrite <-direct,samples. cbn [In]. lia.
Qed.
