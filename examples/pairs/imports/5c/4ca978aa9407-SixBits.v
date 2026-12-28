(* The second difference at stride 64 vanishes modulo 64.
   Check it at row zero for each allowance and propagate via Pascal. *)
From Stdlib Require Import ZArith Arith Lia List.
Require Import PolynomialRows SplitRows.
Require OddArithmetic RowScale ShortPrice.
Import ListNotations.
Open Scope Z_scope.

Definition val n j := Z.of_nat (RowScale.ways n j).
Definition fast n k := poly k (Z.of_nat n)/fact k.
Lemma counted n k : fast n k=val n k.
Proof.
  unfold fast,val. rewrite poly_eq,Z.mul_comm,Z.div_mul;[easy|].
  assert (0<fact k);[|lia].
  clear n. induction k;[easy|]. cbn [fact]. apply Z.mul_pos_pos;lia.
Qed.

Definition base (p k:nat) :=
   ((fast (p+p) k+fast 0 k-2*fast p k) mod (Z.of_nat p) =? 0).
Lemma initial : forallb (base 64) (seq 0 19)=true.
Proof. vm_compute. reflexivity. Qed.

Lemma pascal n k : val (S n) (S k)=val n k+val n (S k).
Proof. unfold val. rewrite RowScale.legal,Nat2Z.inj_add. easy. Qed.
Section Step.
Variable p:nat.
Hypothesis pos:(0<p)%nat.
Hypothesis init:forallb (base p) (seq 0 19)=true.
Lemma bend n k : (k<=18)%nat ->
    (Z.of_nat p | val (n+(p+p)) k + val n k - 2*val (n+p) k).
Proof.
  revert k. induction n;intros k K.
  - pose proof init as I. apply forallb_forall with (x:=k) in I;[|apply in_seq;lia].
    unfold base in I. rewrite !counted,Z.eqb_eq,Z.mod_divide in I by lia. exact I.
  - destruct k.
    + change (Z.of_nat p | 1+1-2*1). exists 0. ring.
    + rewrite !Nat.add_succ_l,!pascal.
      destruct (IHn k ltac:(lia)) as [u U],(IHn (S k) K) as [v V].
      exists (u+v). nia.
Qed.
Definition slope a := val (a+p) 18-val a 18.

Lemma step a t :
 (Z.of_nat p | val (a+p*t+p) 18-val (a+p*t) 18-slope a).
Proof.
  induction t.
  - rewrite Nat.mul_0_r,Nat.add_0_r. unfold slope. exists 0;ring.
  - rewrite Nat.mul_succ_r,Nat.add_assoc.
    rewrite <- (Nat.add_assoc _ p p).
    destruct IHt as [u U],(bend (a+p*t)%nat 18 ltac:(lia)) as [v V]. exists (u+v). nia.
Qed.
Theorem straight a t :
   (Z.of_nat p | val (a+p*t) 18 - (val a 18+Z.of_nat t*slope a)).
Proof.
  induction t.
  - rewrite Nat.mul_0_r,Nat.add_0_r. replace (Z.of_nat 0) with 0 by reflexivity. exists 0;ring.
  - rewrite Nat.mul_succ_r,Nat.add_assoc,Nat2Z.inj_succ.
    destruct IHt as [u U],(step a t) as [v V]. exists (u+v). nia.
Qed.
End Step.

Definition delta a := slope 64 a.
Theorem affine a t :
   (64 | val (a+64*t) 18 - (val a 18+Z.of_nat t*delta a)).
Proof. exact (straight 64 ltac:(lia) initial a t). Qed.

Definition levels : list nat :=
  [0;1;2;6;6;5;6;6;6;6;6;6;6;6;6;6;6;6;6;0;0;3;1;0;0;1;6;0;0;2;1;0;0;1;2;1;1;6;2;1;1;2;4;1;1;3;2;1;1;2;3;0;0;3;1;0;0;1;4;0;0;2;1;0]%nat.
Definition level a := nth a levels 0%nat.
Definition witness (a:nat) :=
  (a+64*(if Nat.eqb a 3 then 14 else if Nat.eqb a 4 then 12 else 0))%nat.
Definition guard (a:nat) :=
  let e:=level a in
  let m:=bits (S e) in
  ((fast (witness a) 18 mod bits e =? 0) &&
    ((Nat.eqb e 6) || (negb (fast a 18 mod m =? 0) &&
    ((fast (a+64) 18-fast a 18) mod m =? 0))))%bool.

Lemma table : forallb guard (seq 0 64)=true.
Proof. vm_compute. reflexivity. Qed.
