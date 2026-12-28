From Stdlib Require Import Arith Bool Lia.

Definition eqN (a b : nat) := a = b.
Definition ltN (a b : nat) := a < b.
Definition leN (a b : nat) := a <= b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition plusN (a b : nat) := a+b.
Definition minusN (a b : nat) := a-b.
Definition timesN (a b : nat) := a*b.
Definition nextN (a : nat) := S a.
Definition zero := 0.
Definition two := 2.
Definition yesB := true.
Definition noB := false.
Definition lost (_k : nat) := 2.
Definition total (k : nat) (acted pick : bool) :=
  if pick then (if acted then 0 else lost k) + k else k+1.

Definition TallyLaw : Prop :=
allN (fun k =>
  both (eqN (total k noB yesB) (plusN k two))
  (both (eqN (total k noB noB) (nextN k))
  (both (eqN (total k yesB yesB) k)
        (eqN (total k yesB noB) (nextN k)))))
.

Definition TinyLaw : Prop :=
allN (fun k =>
  both (ltN (timesN k (lost k)) (plusN (total k noB yesB) (total k noB noB)))
  (both (ltN (total k noB noB) (total k noB yesB))
        (ltN (total k yesB yesB) (total k yesB noB))))
.

Definition FlipLaw : Prop :=
allN (fun a => allN (fun b => allN (fun x => allN (fun y =>
  implies (leN x a) (implies (leN y b)
    (iffP (both (ltN b a) (ltN (minusN a x) (minusN b y)))
          (both (ltN b a) (ltN (plusN a y) (plusN b x)))))))))
.

Definition TieLaw : Prop :=
allN (fun a => allN (fun b => allN (fun x => allN (fun y =>
  implies (leN x a) (implies (leN y b)
    (iffP (both (leN b a) (ltN (minusN a x) (minusN b y)))
          (both (leN b a) (ltN (plusN a y) (plusN b x)))))))))
.

Definition MinimumLaw : Prop :=
allN (fun a => allN (fun b => allN (fun x => allN (fun y =>
  implies (ltN b a) (implies (ltN (minusN a x) (minusN b y)) (leN two (plusN x y)))))))
.

Definition FractionLaw : Prop :=
allN (fun s => allN (fun r => allN (fun u => allN (fun v =>
  implies (leN u s) (implies (leN v r)
    (both (leN (timesN (plusN u v) s) (plusN (timesN u (plusN s r)) (timesN r s)))
          (leN (timesN u (plusN s r)) (plusN (timesN (plusN u v) s) (timesN r s)))))))))
.

Definition SharpLaw : Prop :=
allN (fun s => allN (fun r =>
  eqN (timesN (plusN zero r) s) (plusN (timesN zero (plusN s r)) (timesN r s))))
.

Theorem tally_law : TallyLaw.
Proof.
  intro k. unfold both,eqN,total,noB,yesB,plusN,nextN,lost,two. simpl. lia.
Qed.

Theorem tiny_law : TinyLaw.
Proof.
  intro k. unfold both,ltN,timesN,lost,plusN,total,noB,yesB. simpl. unfold lost. lia.
Qed.

Theorem flip_law : FlipLaw.
Proof.
  intros a b x y. unfold implies,leN,iffP,both,ltN,minusN,plusN. lia.
Qed.

Theorem tie_law : TieLaw.
Proof.
  intros a b x y. unfold implies,leN,iffP,both,ltN,minusN,plusN. lia.
Qed.

Theorem minimum_law : MinimumLaw.
Proof.
  intros a b x y. unfold implies,ltN,minusN,leN,two,plusN. lia.
Qed.

Theorem fraction_law : FractionLaw.
Proof.
  intros s r u v. unfold implies,leN,both,timesN,plusN. intros hu hv.
  pose proof (Nat.mul_le_mono_r _ _ r hu).
  pose proof (Nat.mul_le_mono_r _ _ s hv).
  split; nia.
Qed.

Theorem sharp_law : SharpLaw.
Proof. intros s r. reflexivity. Qed.
