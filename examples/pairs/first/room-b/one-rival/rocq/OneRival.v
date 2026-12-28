From Stdlib Require Import Arith PeanoNat Lia.
Require RivalBound ShortPrice RowScale.
Module L := RowScale.
Module R := RivalBound.

Definition eqN (a b : nat) := a = b.
Definition neN (a b : nat) := a <> b.
Definition leN (a b : nat) := a <= b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition negP (a : Prop) := ~a.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition someN (f : nat -> Prop) := exists i, f i.
Definition timesN (a b : nat) := a*b.
Definition nextN (a : nat) := S a.
Definition oddK k := exists m,k=2*m+1.
Definition warns := L.hit.
Definition common := L.common.
Definition divides := Nat.divide.
Definition power := OddArithmetic.power.

Definition Later : nat -> nat -> Prop :=
fun k n => both (warns n k) (neN n (nextN (timesN 2 k)))
.

Definition Escapes : nat -> nat -> Prop :=
fun k n => both (Later k n) (negP (divides (nextN n) (common k)))
.

Definition UniqueLaw : Prop :=
allN (fun k => allN (fun n => allN (fun m => implies (leN 5 k) (implies (oddK k)
  (implies (Escapes k n) (implies (Escapes k m) (eqN n m)))))))
.

Definition TwiceLaw : Prop :=
allN (fun k => allN (fun n => implies (leN 5 k) (implies (oddK k)
  (implies (Later k n) (divides (nextN n) (timesN (common k) 2))))))
.

Definition ShapeLaw : Prop :=
allN (fun k => allN (fun n => implies (leN 5 k) (implies (oddK k)
  (implies (Escapes k n) (someN (fun d => eqN (nextN k) (power d)))))))
.

Theorem unique_law : UniqueLaw.
Proof.
  intros k n m lo p [[a la] b] [[c lc] e].
  unfold neN,nextN,timesN in la,lc.
  apply (R.unique_outside k n m lo p); unfold R.outside;
    split;[assumption|split;[lia|exact b]|assumption|split;[lia|exact e]].
Qed.

Theorem twice_law : TwiceLaw.
Proof.
  intros k n lo p [a later]. unfold nextN, neN,timesN in *.
  apply (R.later k n lo p a);lia.
Qed.

Theorem shape_law : ShapeLaw.
Proof.
  intros k n lo p [[a _] b]. destruct (R.edge_case n k lo p a b) as [t [_ shape]].
  exists (S t). exact shape.
Qed.
