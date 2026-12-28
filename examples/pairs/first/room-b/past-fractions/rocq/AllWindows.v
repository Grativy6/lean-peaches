From Stdlib Require Import Arith Lia List.
Require FourSites ManyRows StripeProof MovingWindow.
Open Scope nat_scope.

Definition eqN (a b : nat) := a = b.
Definition ltN (a b : nat) := a < b.
Definition leN (a b : nat) := a <= b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition someN (f : nat -> Prop) := exists i, f i.
Definition plusN (a b : nat) := a+b.
Definition timesN (a b : nat) := a*b.
Definition population := MovingWindow.population.
Definition low k d := k mod 2^d.
Definition allLists (P:list nat->Prop) := forall xs,P xs.
Definition someList (P:list nat->Prop) := exists xs,P xs.
Definition inList := @In nat.
Definition uniqueRows := @NoDup nat.
Definition lengthN := @length nat.
Definition reaches := FourSites.reaches.

Definition Missing : nat -> Prop :=
fun k => allN (fun q => allLists (fun xs => implies (uniqueRows xs)
  (implies (allN (fun r => implies (inList r xs) (reaches k q r)))
    (leN (plusN (lengthN xs) 2) k))))
.

Definition Certified : nat -> nat -> nat -> nat -> list nat -> Prop :=
fun b d a x xs => both (uniqueRows xs) (allN (fun k => implies (inList k xs)
  (both (leN a k) (both (ltN k (plusN a x))
    (both (eqN (low k d) b) (Missing k))))))
.

Definition Margin : nat -> nat -> nat -> nat -> nat -> nat -> nat -> Prop :=
fun b d r s m a x => both (ltN 0 (population b d a x))
  (someList (fun xs => both (Certified b d a x xs)
    (leN (timesN (plusN (timesN m r) 1) (population b d a x))
         (timesN (timesN m s) (lengthN xs)))))
.

Definition Prefix : nat -> nat -> nat -> nat -> Prop :=
fun b d r s => someN (fun m => both (ltN 0 m) (someN (fun v =>
  allN (fun x => implies (leN v x) (Margin b d r s m 0 x)))))
.

Definition Uniform : nat -> nat -> nat -> nat -> Prop :=
fun b d r s => someN (fun m => both (ltN 0 m) (someN (fun v =>
  allN (fun a => allN (fun x => implies (leN v x) (Margin b d r s m a x))))))
.

Definition OriginalLaw : Prop :=
both (Prefix 78 7 11 12) (both (Prefix 59 7 3 4)
  (both (Prefix 14 5 47 48) (Prefix 27 5 15 16)))
.

Definition IntervalLaw : Prop :=
both (Uniform 78 7 11 12) (both (Uniform 59 7 3 4)
  (both (Uniform 14 5 47 48) (Uniform 27 5 15 16)))
.

Lemma original b d r s : ManyRows.above b d r s -> Prefix b d r s.
Proof.
  intros [m [M [B H]]]. exists m;split;[exact M|]. exists B.
  intros X L. destruct (H X L) as [R [xs [[N I] P]]].
  split;[exact R|]. exists xs;split;[|exact P].
  split;[exact N|]. intros k K. split;[apply Nat.le_0_l|exact (I k K)].
Qed.

Theorem original_law : OriginalLaw.
Proof.
  destruct StripeProof.four as [A [B [C D]]].
  exact (conj (original _ _ _ _ A) (conj (original _ _ _ _ B)
     (conj (original _ _ _ _ C) (original _ _ _ _ D)))).
Qed.
Theorem interval_law : IntervalLaw.
Proof. exact MovingWindow.every_interval. Qed.
