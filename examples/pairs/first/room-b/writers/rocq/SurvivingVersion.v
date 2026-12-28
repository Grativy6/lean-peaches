From Stdlib Require Import Arith Bool Lia Classical_Prop.

Definition eqN (a b : nat) := a = b.
Definition ltN (a b : nat) := a < b.
Definition leN (a b : nat) := a <= b.
Definition eqB (a b : bool) := a = b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition negP (a : Prop) := ~a.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition allSet (f : (nat -> Prop) -> Prop) := forall s, f s.
Definition allMask (f : (nat -> bool) -> Prop) := forall s, f s.
Definition someN (f : nat -> Prop) := exists i, f i.
Definition nextN (a : nat) := S a.
Definition zero := 0.
Fixpoint retained (a : nat -> bool) (t : nat) : nat :=
  match t with
  | 0 => 0
  | S i => if a i then retained a i else S i
  end.
Definition fromVersion (j i : nat) := Nat.leb j i.

Definition Changed : (nat -> Prop) -> (nat -> bool) -> nat -> Prop :=
fun p a t => both (p t) (negP (p (retained a t)))
.

Definition Enough : (nat -> Prop) -> nat -> (nat -> Prop) -> Prop :=
fun p t log => allMask (fun a => allMask (fun b =>
  implies (allN (fun i => implies (ltN i t) (implies (log i) (eqB (a i) (b i)))))
          (iffP (Changed p a t) (Changed p b t))))
.

Definition Suffix : (nat -> Prop) -> nat -> (nat -> Prop) -> Prop :=
fun p t log => implies (p t) (allN (fun i => implies (ltN i t)
  (implies (someN (fun j => both (leN j (nextN i)) (negP (iffP (p j) (p zero)))))
           (log i))))
.

Definition RangeLaw : Prop :=
allMask (fun a => allN (fun t => leN (retained a t) t))
.

Definition SuffixStartLaw : Prop :=
allN (fun j => allN (fun t => implies (leN j t) (eqN (retained (fromVersion j) t) j)))
.

Definition SuffixLaw : Prop :=
allSet (fun p => allN (fun t => allSet (fun log => iffP (Enough p t log) (Suffix p t log))))
.

Definition RejectedLaw : Prop :=
allSet (fun p => allN (fun t => implies (negP (p t))
  (Enough p t (fun _i => ltN zero zero))))
.

Theorem range_law : RangeLaw.
Proof.
  intros a t. unfold leN. induction t as [|t IH]; [simpl;lia|].
  simpl. destruct (a t); lia.
Qed.

Theorem suffix_start_law : SuffixStartLaw.
Proof.
  intros j t. unfold implies,leN,eqN,fromVersion.
  induction t as [|t IH]; intro h; simpl.
  - lia.
  - destruct (Nat.leb_spec j t); [apply IH|]; lia.
Qed.

Lemma outside (b : nat -> bool) (t i : nat) :
  i<t -> b i=false -> (forall k, i<k -> k<t -> b k=true) -> retained b t = S i.
Proof.
  induction t as [|t IH]; intros hi no rest; [lia|].
  simpl. destruct (Nat.eq_dec i t).
  - subst t. now rewrite no.
  - rewrite rest by lia. apply IH; try assumption; [lia|].
    intros k a c. apply rest; lia.
Qed.

Theorem suffix_law : SuffixLaw.
Proof.
  unfold SuffixLaw,allSet,allN,iffP,Enough,Suffix,allMask,allN,Changed,
    both,implies,ltN,leN,eqB,negP,someN,iffP,zero,nextN.
  intros p t log. split.
  - intros works live i it [j [hj diff]]. apply NNPP. intro missing.
    assert (all : forall m, m<=i -> (p m <-> p (S i))).
    { intros m small.
      set (a := fromVersion m).
      set (b := fun k => if Nat.eqb k i then false else a k).
      assert (same : forall k, k<t -> log k -> a k=b k).
      { intros k _ logged. unfold b. destruct (Nat.eqb_spec k i).
        - subst k. contradiction.
        - reflexivity. }
      assert (left : retained a t=m).
      { exact (suffix_start_law m t ltac:(unfold leN;lia)). }
      assert (right : retained b t=S i).
      { apply outside; [exact it|unfold b;now rewrite Nat.eqb_refl|].
        intros k lo hi. unfold b,a,fromVersion. destruct (Nat.eqb_spec k i); [lia|].
        apply Nat.leb_le. lia. }
      specialize (works a b same). rewrite left,right in works. tauto. }
    apply diff. pose proof (all 0 (Nat.le_0_l i)) as start.
    destruct (Nat.eq_dec j (S i)) as [eq|ne].
    + subst j. tauto.
    + specialize (all j ltac:(lia)). tauto.
  - intros sufficient a b same.
    destruct (classic (p t)) as [live|bad]; [|tauto].
    assert (pair : forall n, n<=t -> (p (retained a n) <-> p (retained b n))).
    { intros n. induction n as [|i IH]; intro bound; [simpl; tauto|].
      destruct (classic (log i)) as [yes|missing].
      - simpl. rewrite (same i bound yes). destruct (b i); [apply IH;lia|tauto].
      - assert (flat : forall j, j<=S i -> (p j <-> p 0)).
        { intros j l. apply NNPP. intro diff. apply missing.
          apply (sufficient live i bound). exists j. auto. }
        pose proof (flat _ (range_law a (S i))) as left.
        pose proof (flat _ (range_law b (S i))) as right. tauto. }
    specialize (pair t ltac:(lia)). tauto.
Qed.

Theorem rejected_law : RejectedLaw.
Proof.
  intros p t no a b same. unfold iffP,Changed,both,negP in *. tauto.
Qed.
