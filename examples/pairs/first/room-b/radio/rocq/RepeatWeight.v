From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.

Definition eqN (a b : nat) := a = b.
Definition ltN (a b : nat) := a < b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition allB (f : bool -> Prop) := forall i, f i.
Definition plusN (a b : nat) := a+b.
Definition timesN (a b : nat) := a*b.
Definition zero := 0.
Definition one := 1.
Definition yesB := true.
Definition noB := false.
Definition rows : list (nat * (list nat * list nat)) := [
  (4, ([20], [3;17]));
  (1, ([20], [20]));
  (1, ([3;4;5;8], [20]));
  (1, ([2;3;15], [2;4;4;10]));
  (1, ([7;13], [1;19]));
  (1, ([20], [20]));
  (1, ([20], [20]));
  (3, ([20], [20]));
  (3, ([20], [1;19]));
  (2, ([20], [20]));
  (2, ([20], [20]));
  (2, ([20], [20]));
  (2, ([20], [20]));
  (4, ([20], [5;15]));
  (2, ([20], [20]));
  (2, ([20], [20]));
  (2, ([20], [20]));
  (2, ([20], [20]));
  (2, ([20], [20]));
  (2, ([20], [20]));
  (2, ([20], [3;4;6;7]));
  (1, ([20], [20]));
  (1, ([20], [20]));
  (1, ([20], [20]));
  (1, ([20], [20]));
  (1, ([20], [20]));
  (1, ([20], [20]));
  (1, ([20], [20]));
  (4, ([20], [20]));
  (4, ([20], [20]));
  (4, ([20], [20]));
  (2, ([20], [20]));
  (2, ([20], [20]));
  (2, ([20], [20]));
  (2, ([20], [20]));
  (2, ([20], [20]));
  (2, ([20], [20]));
  (1, ([20], [20]));
  (1, ([1;9;10], [20]));
  (1, ([20], [3;17]));
  (1, ([20], [20]));
  (1, ([20], [20]));
  (1, ([20], [20]));
  (1, ([20], [20]));
  (1, ([20], [20]));
  (2, ([20], [20]));
  (2, ([20], [20]));
  (2, ([20], [20]));
  (2, ([20], [2;2;5;11]));
  (1, ([20], [20]));
  (1, ([20], [20]));
  (1, ([20], [20]));
  (1, ([20], [20]));
  (1, ([20], [20]));
  (1, ([20], [20]));
  (1, ([20], [20]));
  (1, ([20], [20]));
  (1, ([1;1;2;5;11], [1;3;7;9]));
  (1, ([8;12], [1;6;13]));
  (1, ([1;1;7;11], [1;19]));
  (1, ([20], [20]));
  (1, ([20], [20]));
  (1, ([20], [20]));
  (1, ([20], [20]));
  (1, ([20], [20]));
  (1, ([20], [20]));
  (1, ([20], [20]));
  (1, ([20], [20]));
  (1, ([20], [20]));
  (1, ([20], [20]));
  (1, ([20], [20]));
  (1, ([20], [20]));
  (1, ([2;18], [4;16]));
  (1, ([1;3;4;5;7], [1;19]));
  (1, ([1;2;2;15], [1;1;18]));
  (1, ([20], [20]));
  (1, ([6;14], [20]));
  (1, ([20], [20]));
  (1, ([20], [20]));
  (1, ([20], [20]));
  (1, ([20], [20]));
  (1, ([20], [20]));
  (1, ([20], [20]));
  (1, ([20], [20]));
  (1, ([20], [20]));
  (1, ([20], [20]))].
Fixpoint pairs (v : list nat) : nat :=
  match v with
  | [] => 0
  | k :: tail => k * list_sum tail + pairs tail
  end.
Definition localCost (b : bool) (r : nat * (list nat * list nat)) :=
  if b then pairs (snd (snd r)) else pairs (fst (snd r)).
Definition once (b : bool) := list_sum (map (localCost b) rows).
Definition extra (b : bool) :=
  list_sum (map (fun r => (fst r - 1) * localCost b r) rows).
Definition loss (b : bool) (n d : nat) := once b * d + extra b * n.
Definition contexts := length rows.
Definition positions := list_sum (map fst rows).

Definition DataLaw : Prop :=
both (eqN contexts 86) (both (eqN positions 126)
  (both (eqN (once noB) 1111) (both (eqN (extra noB) zero)
    (both (eqN (once yesB) 981) (eqN (extra yesB) 684)))))
.

Definition LossLaw : Prop :=
allB (fun b => allN (fun n => allN (fun d =>
  eqN (loss b n d) (plusN (timesN (once b) d) (timesN (extra b) n)))))
.

Definition CrossingLaw : Prop :=
allN (fun n => allN (fun d => implies (ltN zero d)
  (both (iffP (ltN (loss yesB n d) (loss noB n d)) (ltN (timesN 342 n) (timesN 65 d)))
  (both (iffP (eqN (loss yesB n d) (loss noB n d)) (eqN (timesN 342 n) (timesN 65 d)))
        (iffP (ltN (loss noB n d) (loss yesB n d)) (ltN (timesN 65 d) (timesN 342 n)))))))
.

Definition TieLaw : Prop :=
eqN (loss yesB 65 342) (loss noB 65 342)
.

Definition EndsLaw : Prop :=
both (ltN (loss yesB zero one) (loss noB zero one))
     (ltN (loss noB one one) (loss yesB one one))
.

Theorem data_law : DataLaw.
Proof. vm_compute. repeat split; reflexivity. Qed.

Theorem loss_law : LossLaw.
Proof. intros b n d. reflexivity. Qed.

Theorem crossing_law : CrossingLaw.
Proof.
  pose proof data_law as H.
  unfold DataLaw, both, eqN in H.
  destruct H as [_ [_ [a [b [c e]]]]].
  intros n d h. unfold both,iffP,eqN,ltN,timesN,loss.
  rewrite a,b,c,e. unfold zero. lia.
Qed.

Theorem tie_law : TieLaw.
Proof.
  apply (proj2 (proj1 (proj2 (crossing_law 65 342 ltac:(unfold ltN,zero; lia))))).
  unfold timesN,eqN. apply Nat.mul_comm.
Qed.

Theorem ends_law : EndsLaw.
Proof.
  split.
  - apply (proj2 (proj1 (crossing_law zero one ltac:(unfold ltN,zero,one; lia)))).
    unfold timesN,ltN,zero,one. lia.
  - apply (proj2 (proj2 (proj2 (crossing_law one one ltac:(unfold ltN,zero,one; lia))))).
    unfold timesN,ltN,zero,one. lia.
Qed.
