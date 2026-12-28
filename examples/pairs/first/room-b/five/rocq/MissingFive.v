From Stdlib Require Import Arith Lia.

Definition eqN (a b : nat) := a = b.
Definition leN (a b : nat) := a <= b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition either (a b : Prop) := a \/ b.
Definition negP (a : Prop) := ~a.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition timesN (a b : nat) := a*b.
Definition one := 1.
Definition two := 2.
Record Account := account { blue : nat; green : nat; posB : 0<blue; posG : 0<green }.
Definition allTypes (f : Type -> Prop) := forall T : Type, f T.
Definition allAcc (f : Account -> Prop) := forall a, f a.
Definition allTags (K : Type) (f : (Account -> K) -> Prop) := forall tag, f tag.
Definition someReader (K : Type) (f : (nat -> nat -> K -> nat -> Prop) -> Prop) := exists d, f d.
Definition divisor (p n : nat) := Nat.divide p n.
Definition label (p : nat) := 2<=p /\ forall d, divisor d p -> d=1 \/ d=p.
Definition gcdN := Nat.gcd.
Definition quotN := Nat.div.
Definition leftInput := account 6 1 ltac:(lia) ltac:(lia).
Definition rightInput := account 30 5 ltac:(lia) ltac:(lia).

Definition Shared : Account -> nat :=
fun a => gcdN (blue a) (green a)
.

Definition Top : Account -> nat :=
fun a => quotN (blue a) (Shared a)
.

Definition Bottom : Account -> nat :=
fun a => quotN (green a) (Shared a)
.

Definition Agree : Account -> Account -> Prop :=
fun a b => both (eqN (Top a) (Top b)) (eqN (Bottom a) (Bottom b))
.

Definition Used : Account -> nat -> Prop :=
fun a p => both (label p) (divisor p (timesN (blue a) (green a)))
.

Definition Lost : Account -> nat -> Prop :=
fun a p => both (label p) (both (divisor p (Shared a))
  (negP (divisor p (timesN (Top a) (Bottom a)))))
.

Definition Reads : forall K : Type, (Account -> K) -> (Account -> nat -> Prop) -> Prop :=
fun K tag test => someReader K (fun d => allAcc (fun a => allN (fun p =>
  iffP (d (Top a) (Bottom a) (tag a) p) (test a p))))
.

Definition LabelLaw : Prop :=
allN (fun p => iffP (label p)
  (both (leN two p) (allN (fun d => implies (divisor d p) (either (eqN d one) (eqN d p))))))
.

Definition RestoreLaw : Prop :=
allAcc (fun a => both (eqN (timesN (Shared a) (Top a)) (blue a))
                      (eqN (timesN (Shared a) (Bottom a)) (green a)))
.

Definition SplitLaw : Prop :=
allAcc (fun a => allN (fun p => implies (label p)
  (iffP (divisor p (timesN (blue a) (green a)))
        (either (divisor p (timesN (Top a) (Bottom a))) (divisor p (Shared a))))))
.

Definition AgreementLaw : Prop :=
allAcc (fun a => allAcc (fun b => implies (Agree a b)
  (iffP (allN (fun p => iffP (Lost a p) (Lost b p)))
        (allN (fun p => iffP (Used a p) (Used b p))))))
.

Definition MinimalLaw : Prop :=
allTypes (fun K => allTags K (fun tag => iffP (Reads K tag Used) (Reads K tag Lost)))
.

Definition FiveLaw : Prop :=
both (Agree leftInput rightInput)
  (both (Lost rightInput 5) (negP (Used leftInput 5)))
.

Theorem label_law : LabelLaw.
Proof. intro p. split; trivial. Qed.

Lemma revert_div (g m : nat) (p : 0<g) (h : divisor g m) : g*(m/g)=m.
Proof.
  destruct h as [k e]. rewrite <- (Nat.div_unique m g k 0 ltac:(lia) ltac:(nia)). nia.
Qed.

Theorem restore_law : RestoreLaw.
Proof.
  intro a. assert (pos : 0 < Shared a).
  { unfold Shared,gcdN. pose proof (posB a).
    destruct (Nat.eq_dec (Nat.gcd (blue a) (green a)) 0) as [bad|good]; [|lia].
    pose proof (Nat.gcd_eq_0_l _ _ bad). lia. }
  split; apply revert_div; [exact pos|apply Nat.gcd_divide_l|exact pos|apply Nat.gcd_divide_r].
Qed.

Lemma product (p m n : nat) (prime : label p) :
  divisor p (m*n) <-> divisor p m \/ divisor p n.
Proof.
  unfold divisor in *. split.
  - intro h. destruct (proj2 prime _ (Nat.gcd_divide_l p m)) as [one|full].
    + right. exact (Nat.gauss _ _ _ h one).
    + left. rewrite <- full at 1. apply Nat.gcd_divide_r.
  - intros [a|b]; [now apply Nat.divide_mul_l|now apply Nat.divide_mul_r].
Qed.

Theorem split_law : SplitLaw.
Proof.
  intros a p prime. destruct (restore_law a) as [b g].
  unfold eqN,timesN in b,g. unfold iffP,either,timesN.
  rewrite <- b at 1. rewrite <- g at 1.
  repeat rewrite (product p _ _ prime). tauto.
Qed.

Lemma divide_dec (p n : nat) (prime : label p) : divisor p n \/ ~divisor p n.
Proof.
  pose proof (proj1 prime) as large. unfold divisor.
  destruct (Nat.eq_dec (n mod p) 0) as [yes|no].
  - left. exists (n/p). pose proof (Nat.div_mod n p ltac:(lia)). nia.
  - right. intros [k h]. apply no. symmetry. apply (Nat.mod_unique n p k 0); nia.
Qed.

Lemma remove (a : Account) (p : nat) :
  Lost a p <-> Used a p /\ ~divisor p (Top a*Bottom a).
Proof.
  unfold Lost,Used,both,negP,timesN. split.
  - intros [prime [gone miss]]. split; [split; [exact prime|]|exact miss].
    apply (proj2 (split_law a p prime)). now right.
  - intros [[prime all] miss]. split;[exact prime|]. split;[|exact miss].
    destruct (proj1 (split_law a p prime) all) as [bad|ok]; [contradiction|exact ok].
Qed.

Lemma restore_all (a : Account) (p : nat) :
  Used a p <-> Lost a p \/ (label p /\ divisor p (Top a*Bottom a)).
Proof.
  split.
  - intros [prime h]. destruct (divide_dec p (Top a*Bottom a) prime) as [yes|no].
    + right. auto.
    + left. apply remove. split; [split; assumption|exact no].
  - intros [lost|[prime seen]].
    + exact (proj1 (proj1 (remove a p) lost)).
    + split; [exact prime|]. apply (proj2 (split_law a p prime)). now left.
Qed.

Theorem agreement_law : AgreementLaw.
Proof.
  intros a b [up down]. unfold eqN in up,down. unfold iffP,allN,iffP. split.
  - intros h p. rewrite (restore_all a p),(restore_all b p),up,down,(h p). reflexivity.
  - intros h p. rewrite (remove a p),(remove b p),up,down,(h p). reflexivity.
Qed.

Theorem minimal_law : MinimalLaw.
Proof.
  intros K tag. split.
  - intros [d ok]. exists (fun a b k p => d a b k p /\ ~divisor p (a*b)).
    intros x p. unfold iffP. rewrite (remove x p). specialize (ok x p).
    unfold iffP in ok. now rewrite ok.
  - intros [d ok]. exists (fun a b k p => d a b k p \/ (label p /\ divisor p (a*b))).
    intros x p. unfold iffP. rewrite (restore_all x p). specialize (ok x p).
    unfold iffP in ok. now rewrite ok.
Qed.

Theorem five_law : FiveLaw.
Proof.
  assert (five : label 5).
  { split; [lia|]. intros d divides.
    pose proof (Nat.divide_pos_le d 5 ltac:(lia) divides) as bound.
    destruct divides as [k e]. assert (d=0 \/ d=1 \/ d=2 \/ d=3 \/ d=4 \/ d=5) by lia.
    repeat match goal with H : _ \/ _ |- _ => destruct H end; subst; lia. }
  split; [split;reflexivity|]. split.
  - split; [exact five|]. change (Nat.divide 5 5 /\ ~Nat.divide 5 6).
    split; [apply Nat.divide_refl|intros [k e]; lia].
  - intros [_ [k e]]. change (6*1=k*5) in e. lia.
Qed.
