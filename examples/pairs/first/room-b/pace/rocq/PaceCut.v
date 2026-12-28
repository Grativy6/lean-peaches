From Stdlib Require Import Arith Lia.

Definition eqN (a b : nat) := a = b.
Definition neN (a b : nat) := a <> b.
Definition ltN (a b : nat) := a < b.
Definition leN (a b : nat) := a <= b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition negP (a : Prop) := ~a.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition someN (f : nat -> Prop) := exists i, f i.
Definition timesN (a b : nat) := a*b.
Definition nextN (a : nat) := S a.
Definition zero := 0.
Definition two := 2.

Definition Visible : nat -> Prop :=
fun h => allN (fun r => allN (fun f =>
  implies (ltN r h) (implies (ltN f h)
  (implies (ltN zero f) (implies (leN f r) (implies (ltN (nextN f) h)
    (neN (timesN f h) (timesN (nextN f) r))))))))
.

Definition Factor : nat -> Prop :=
fun h => someN (fun m => someN (fun d =>
  both (leN two m) (both (leN two d) (eqN h (timesN m d)))))
.

Definition First : nat -> nat -> Prop :=
fun t h => both (ltN t h) (both (Visible h)
  (allN (fun j => implies (ltN t j) (implies (Visible j) (leN h j)))))
.

Definition RepeatLaw : Prop :=
allN (fun h => iffP (negP (Visible h)) (Factor h))
.

Definition OrdinaryLaw : Prop :=
allN (fun h => iffP (Visible h) (negP (Factor h)))
.

Definition EighteenLaw : Prop :=
negP (Visible 18)
.

Definition NineteenLaw : Prop :=
Visible 19
.

Definition FirstLaw : Prop :=
First 17 19
.

Definition EmptyLaw : Prop :=
both (Visible zero) (both (Visible 1) (Visible two))
.

Lemma search (P : nat -> Prop) (dec : forall i, {P i}+{~ P i}) (k : nat) :
  {exists i, i <= k /\ P i} + {forall i, i <= k -> ~ P i}.
Proof.
  induction k as [|k IH].
  - destruct (dec 0) as [yes|no].
    + left. exists 0. auto.
    + right. intros i h. replace i with 0 by lia. exact no.
  - destruct IH as [yes|none].
    + left. destruct yes as [i [h p]]. exists i. split; [lia|exact p].
    + destruct (dec (S k)) as [yes|no].
      * left. exists (S k). auto.
      * right. intros j h. destruct (Nat.eq_dec j (S k)) as [eq|ne].
        -- now rewrite eq.
        -- apply none. lia.
Qed.

Lemma factors_dec (h : nat) : {Factor h}+{~ Factor h}.
Proof.
  unfold Factor,someN,both,leN,two,eqN,timesN.
  set (T := fun m d => 2<=m /\ 2<=d /\ h=m*d).
  assert (td : forall m d, {T m d}+{~ T m d}).
  { intros m d. unfold T. destruct (le_dec 2 m), (le_dec 2 d), (Nat.eq_dec h (m*d)); auto; right; tauto. }
  assert (row : forall m, {exists d, d<=h /\ T m d}+{~exists d, d<=h /\ T m d}).
  { intro m. destruct (search (T m) (td m) h) as [yes|no].
    - left; exact yes.
    - right; intros [d [bound hit]]; exact (no d bound hit). }
  destruct (search (fun m => exists d, d<=h /\ T m d) row h) as [yes|no].
  - left. destruct yes as [m [_ [d [_ t]]]]. now exists m,d.
  - right. intros [m [d t]]. unfold T in t. apply (no m ltac:(nia)). exists d. split; [nia|exact t].
Qed.

Theorem ordinary_law : OrdinaryLaw.
Proof.
  unfold OrdinaryLaw,Visible,Factor,allN,someN,both,iffP,negP,implies,
    ltN,leN,eqN,neN,timesN,nextN,zero,two.
  intro h. split.
  - intros eligible [m [d [m2 [d2 eq]]]].
    destruct m as [|f]; [lia|].
    apply (eligible (f*d) f); nia.
  - intros none r f bound _ pos le hold same. apply none.
    exists (S f),(h-r). repeat split; nia.
Qed.

Theorem repeat_law : RepeatLaw.
Proof.
  intro h. split.
  - intro bad. destruct (factors_dec h) as [yes|no]; [exact yes|].
    exfalso. exact (bad (proj2 (ordinary_law h) no)).
  - intros f v. exact (proj1 (ordinary_law h) v f).
Qed.

Theorem eighteen_law : EighteenLaw.
Proof.
  apply (proj2 (repeat_law 18)). exists 2,9. unfold both,leN,two,eqN,timesN. lia.
Qed.

Theorem nineteen_law : NineteenLaw.
Proof.
  apply (proj2 (ordinary_law 19)).
  unfold Factor,someN,both,leN,two,eqN,timesN.
  intros [m [d [a [b h]]]].
  assert (m=2 \/ m=3 \/ m=4 \/ d=2 \/ d=3 \/ d=4) by nia.
  repeat match goal with H : _ \/ _ |- _ => destruct H end; subst; lia.
Qed.

Theorem first_law : FirstLaw.
Proof.
  unfold FirstLaw,First,both,ltN,implies,leN,allN.
  split; [lia|]. split; [exact nineteen_law|].
  intros j after ok. destruct (Nat.eq_dec j 18) as [eq|ne].
  - subst j. exfalso. exact (eighteen_law ok).
  - lia.
Qed.

Theorem empty_law : EmptyLaw.
Proof.
  unfold EmptyLaw,Visible,allN,both,two,zero,ltN,nextN,neN,timesN,leN,implies.
  repeat split; intros; lia.
Qed.
