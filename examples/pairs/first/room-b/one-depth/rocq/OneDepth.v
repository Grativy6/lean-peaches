From Stdlib Require Import Arith ZArith Lia.
Require DepthWords.

Definition eqN (a b : nat) := a = b.
Definition neN (a b : nat) := a <> b.
Definition leN (a b : nat) := a <= b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition payment k q := DepthWords.charge (Z.of_nat k) q.
Definition prediction k q := DepthWords.tag (Z.of_nat k) q.
Definition agrees p k l :=
  (Z.of_nat k mod DepthWords.size p=Z.of_nat l mod DepthWords.size p)%Z.
Definition reflects k l := DepthWords.pair (Z.of_nat k) (Z.of_nat l).
Definition cut k := (Z.of_nat k mod 256=187 \/ Z.of_nat k mod 256=206)%Z.

Definition Selects : nat -> Prop :=
fun p => allN (fun k => allN (fun l => allN (fun q => allN (fun r =>
  implies (agrees p k l) (implies (leN 8 q) (implies (leN 8 r)
   (implies (eqN (payment k q) 2) (implies (eqN (payment l r) 2) (eqN q r)))))))))
.

Definition Decides : nat -> Prop :=
fun p => allN (fun k => allN (fun l => implies (agrees p k l)
  (allN (fun q => implies (leN 8 q) (eqN (payment k q) (payment l q))))))
.

Definition ReadsOne : nat -> Prop :=
fun p => allN (fun k => allN (fun l => implies (agrees p k l)
  (eqN (payment k 8) (payment l 8))))
.

Definition Compares : nat -> Prop :=
fun p => allN (fun k => allN (fun l => allN (fun u => allN (fun v =>
   implies (reflects k l) (implies (reflects u v) (implies (agrees p k u)
     (iffP (neN (payment k 8) (payment l 8)) (neN (payment u 8) (payment v 8)))))))))
.

Definition ScheduleLaw : Prop :=
allN (fun k => allN (fun q => implies (leN 8 q)
  (eqN (payment k q) (prediction k q))))
.

Definition UniqueLaw : Prop :=
allN (fun k => allN (fun q => allN (fun r => implies (leN 8 q) (implies (leN 8 r)
  (implies (eqN (payment k q) 2) (implies (eqN (payment k r) 2) (eqN q r)))))))
.

Definition MirrorLaw : Prop :=
allN (fun k => allN (fun l => implies (reflects k l)
  (iffP (neN (payment k 8) (payment l 8)) (cut k))))
.

Definition SelectLaw : Prop :=
allN (fun p => iffP (Selects p) (leN 18 p))
.

Definition DecideLaw : Prop :=
allN (fun p => iffP (Decides p) (leN 76 p))
.

Definition PriceLaw : Prop :=
allN (fun p => both (iffP (ReadsOne p) (leN 9 p)) (iffP (Compares p) (leN 8 p)))
.

Theorem schedule_law : ScheduleLaw.
Proof.
  intros k q _. unfold eqN,payment,prediction,DepthWords.charge,DepthWords.tag.
  now rewrite DepthWords.same.
Qed.
Theorem unique_law : UniqueLaw.
Proof. intros k q r _ _. exact (DepthWords.at_most_one (Z.of_nat k) q r). Qed.
Theorem mirror_law : MirrorLaw.
Proof. intros k l M. exact (DepthWords.mirror _ _ M). Qed.
Theorem select_law : SelectLaw.
Proof. exact DepthWords.depth_price. Qed.
Theorem decide_law : DecideLaw.
Proof. exact DepthWords.whole_price. Qed.
Theorem price_law : PriceLaw.
Proof. intro p. split;[exact (DepthWords.single_price p)|exact (DepthWords.twins_price p)]. Qed.
