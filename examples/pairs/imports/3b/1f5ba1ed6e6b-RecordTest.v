From Stdlib Require Import List ZArith Arith Bool Lia.
Require Import ResidueRow TurnsScreen LiftLabels LabelProgram AllExponents.
Import ListNotations.
Require Import CutoffSteps JoinPrefix EighteenRows SortedGap.
Local Open Scope nat_scope.
Require Import OddPositions PolynomialRows SplitRows.
Local Open Scope Z_scope.
Require Import Ends16 CrossLists.

(* Reuse the integer polynomial for the real count. Evaluate one running
   falling product instead of multiplying every shorter prefix again. *)
Fixpoint fast (k:nat) (x:Z) := match k with
 | O=>(1,1)
 | S i=>let '(a,b):=fast i x in let y:=a*(x-Z.of_nat i) in (y,b*Z.of_nat k+y)
 end.
Lemma exact_fast k x : fast k x=(falling k x,poly k x).
Proof.
  induction k as [|i IH];[easy|].
  cbn [fast];rewrite IH;cbn [falling poly];f_equal;ring.
Qed.
Definition countAt x := snd (fast 16 x) / PolynomialRows.fact 16.
Lemma counted n : countAt (Z.of_nat n)=value n.
Proof.
  unfold countAt;rewrite exact_fast;cbn [snd]. rewrite poly_eq.
  rewrite Z.mul_comm,Z.div_mul;[reflexivity|vm_compute;discriminate].
Qed.

Definition roof h := goal+bits (4200-h).
Definition bankValue : Z := 107147677900122307955347471.
Definition check (t:record) :=
  let v:=countAt (row t) in
  (fromD t<=?toD t)%nat && (toD t<=?184)%nat && (high t<?4200)%nat &&
  (0<=?row t) && (goal<?v) && (v<?roof (high t)) && (roof (S (high t))<=?v) &&
  (v mod bankValue=?goal mod bankValue) && (v mod bits (toD t)=?0) && checkGap t.

Lemma bank_all p (pr:D.prime p) (cap:(16<p<=82)%nat) : (Z.of_nat p|bankValue).
Proof.
  assert (T:forallb (fun q=>negb (isPrime q) || (bankValue mod Z.of_nat q=?0))
     (seq 17 66)=true) by (vm_compute;reflexivity).
  pose proof (proj1 (forallb_forall _ _) T p ltac:(apply in_seq;lia)) as h.
  cbv beta in h. rewrite (proj2 (prime_test _) pr) in h. cbn [negb orb] in h.
  apply Z.mod_divide;[lia|apply Z.eqb_eq;exact h].
Qed.
Lemma paid n (eq:value n mod bankValue=goal mod bankValue) : bank n.
Proof.
  intros p pr lo hi. apply Nat2Z.inj;rewrite !Nat2Z.inj_mod,Nat2Z.inj_pow.
  change (value n mod Z.of_nat p=goal mod Z.of_nat p).
  pose proof (bank_all p pr (conj lo hi)) as d.
  rewrite <- (Z.mod_mod_divide _ _ _ d),eq. exact (Z.mod_mod_divide _ _ _ d).
Qed.
Definition low n d := bank n /\ goal<value n /\ zeroAt n d.
Definition reads n h d := low n d /\ (h<=4200)%nat /\ value n < roof h.
Definition possible h d := exists n,reads n h d.
Definition offered Q n h d :=
    fits Q n 4200 /\ (16<n)%nat /\ (h<=4200)%nat /\
    goal<value n /\ value n < roof h /\ value n mod bits d = goal mod bits d.
Definition imitates Q w :=
    forall h d,(h+d<=w)%nat -> exists n,offered Q n h d.
Definition allGood := forallb check.
