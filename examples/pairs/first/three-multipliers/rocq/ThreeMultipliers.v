From Stdlib Require Import List Arith PeanoNat ZArith Lia Bool.
Require RowScale DeeperRows LabelProgram PrimeLabel IntegerShifts FarRow GateList FourRecords FinalRows SightLine.
Local Open Scope nat_scope.
Definition Names := list nat.
Definition allN (p:nat->Prop) := forall i,p i.
Definition allL (p:Names->Prop) := forall xs,p xs.
Definition given (p q:Prop) := p->q.
Definition both (p q:Prop) := p /\ q.
Definition either (p q:Prop) := p \/ q.
Definition iffP (p q:Prop) := p <-> q.
Definition eqN (x y:nat) := x=y.
Definition neN (x y:nat) := x<>y.
Definition leN (x y:nat) := x<=y.
Definition ltN (x y:nat) := x<y.
Definition remN := Nat.modulo.
Definition mulN (x y:nat) := x*y.
Definition prime := DeeperRows.prime.
Definition product (a p e:nat) := a*p^e.
Definition power (n b:nat) := RowScale.ways n 16=2^b.
Definition label (b a:nat) := (Z.of_nat b mod LabelProgram.full=Z.of_nat a)%Z.
Definition far := FarRow.far.
Definition inputs := FinalRows.input.
Definition primary := FinalRows.primary.
Definition pureHit := FinalRows.pure.
Definition later := FinalRows.candidate.
Definition low (n i:nat) := FourRecords.low n=Z.of_nat i.
Definition small (n i:nat) := FourRecords.rem n=Z.of_nat i.
Definition special (n:nat) := FourRecords.rem n=6033%Z.
Definition len := @length nat.
Definition distinct := @NoDup nat.
Definition containsN := @In nat.
Definition pairFits := FinalRows.works.
Definition changes := forall s r, In s FinalRows.endings -> In r FinalRows.endings ->
    FinalRows.adaptive (SightLine.seed s)=FinalRows.adaptive (SightLine.seed r) -> s=r.
Definition readFixed (x y i j:nat) :=
    FinalRows.rigid (Z.of_nat x) i j=FinalRows.rigid (Z.of_nat y) i j.
Definition readAdaptive (x y:nat) :=
    FinalRows.adaptive (Z.of_nat x)=FinalRows.adaptive (Z.of_nat y).
Local Opaque RowScale.ways FinalRows.pure FinalRows.primary FinalRows.candidate FinalRows.input.

Definition after : nat -> nat -> nat -> nat -> Prop :=
  fun n a p e => both (ltN 33 n) (both (prime p) (both (ltN 0 e) (power n (product a p e))))
.

Definition allLater : Names -> Prop :=
  fun xs => allN (fun n => given (containsN n xs) (later n))
.

Definition PrimeLaw : Prop :=
  given (inputs) (allN (fun x => allN (fun y =>
    given (primary x) (given (primary y) (
    eqN x y)))))
.

Definition FirstLaw : Prop :=
  pureHit 33
.

Definition PureLaw : Prop :=
  allN (fun n => given (pureHit n) (given (neN n 33) (
    both (low n 1) (small n 1))))
.

Definition NoSecondLaw : Prop :=
  given (inputs) (allN (fun x => allN (fun y =>
    given (pureHit x) (given (neN x 33) (given (pureHit y) (
    given (neN y 33) (
    eqN x y)))))))
.

Definition ThirdLaw : Prop :=
  allN (fun n => given (pureHit n) (
    iffP (eqN (remN n 3) 0) (eqN n 33)))
.

Definition OldLabelLaw : Prop :=
  allN (fun n => allN (fun a => allN (fun p =>
    allN (fun e => given (leN 1 a) (given (leN a 3) (
    given (after n a p e) (
    both (ltN 100 p) (label (product a p e) a))))))))
.

Definition ThreeResiduesLaw : Prop :=
  allN (fun n => allN (fun b => given (power n b) (
    given (label b 2) (
    either (eqN (remN n 25) 2) (either (eqN (remN n 25) 6) (eqN (remN n 25) 10))))))
.

Definition DoubledLaw : Prop :=
  allN (fun n => allN (fun p => allN (fun e =>
    given (after n 2 p e) (
    both (either (low n 2) (low n 10)) (small n 2)))))
.

Definition TripledLaw : Prop :=
  allN (fun n => allN (fun p => allN (fun e =>
    given (after n 3 p e) (
    both (low n 3) (either (small n 3) (special n))))))
.

Definition LargeLaw : Prop :=
  allN (fun n => allN (fun p => allN (fun e =>
    given (after n 32 p e) (given (far p) (
    both (low n 1) (small n 33))))))
.

Definition FourLaw : Prop :=
  given (inputs) (allL (fun xs => given (distinct xs) (
    given (allLater xs) (
    leN (len xs) 4))))
.

Definition ShortPairLaw : Prop :=
  allN (fun i => allN (fun j => given (leN i j) (
    given (ltN j 11) (
    iffP (pairFits i j) (both (eqN i 0) (eqN j 10))))))
.

Definition TwoStepsLaw : Prop :=
  changes
.

Definition EarliestLaw : Prop :=
  given (inputs) (allN (fun x => allN (fun y =>
    given (later x) (given (later y) (
    iffP (readFixed x y 0 10) (eqN x y))))))
.

Definition ChangingLaw : Prop :=
  given (inputs) (allN (fun x => allN (fun y =>
    given (later x) (given (later y) (
    iffP (readAdaptive x y) (eqN x y))))))
.

Theorem prime_law : PrimeLaw.
Proof.
  exact FinalRows.at_most_one.
Qed.

Theorem first_law : FirstLaw.
Proof.
  exact FinalRows.start.
Qed.

Theorem pure_law : PureLaw.
Proof.
  exact FinalRows.first.
Qed.

Theorem no_second_law : NoSecondLaw.
Proof.
  exact FinalRows.no_second.
Qed.

Theorem third_law : ThirdLaw.
Proof.
  exact FinalRows.one_bit.
Qed.

Theorem old_label_law : OldLabelLaw.
Proof.
  intros n a p e lo hi [late [pr [ne eq]]].
  exact (PrimeLabel.old_label n a p e pr (conj lo hi) late eq).
Qed.

Theorem three_residues_law : ThreeResiduesLaw.
Proof.
  intros n b eq h. pose proof (IntegerShifts.three_residues n b eq h) as a.
  change (n mod 25=2 \/ n mod 25=6 \/ n mod 25=10).
  replace 25%Z with (Z.of_nat 25) in a by reflexivity.
  rewrite <-!Nat2Z.inj_mod in a;lia.
Qed.

Theorem doubled_law : DoubledLaw.
Proof.
  intros n p e [late [pr [ne eq]]].
  pose proof (FourRecords.narrow n 2 p e ltac:(lia) pr ne late eq) as h.
  cbn [GateList.goal] in h. rewrite Bool.andb_true_iff,Bool.orb_true_iff,!Z.eqb_eq in h;exact h.
Qed.

Theorem tripled_law : TripledLaw.
Proof.
  intros n p e [late [pr [ne eq]]].
  pose proof (FourRecords.narrow n 3 p e ltac:(lia) pr ne late eq) as h.
  cbn [GateList.goal] in h. rewrite Bool.andb_true_iff,Bool.orb_true_iff,!Z.eqb_eq in h;exact h.
Qed.

Theorem large_law : LargeLaw.
Proof.
  intros n p e [late [pr [ne eq]]] f.
  exact (FourRecords.far_record n p e pr f late eq).
Qed.

Theorem four_law : FourLaw.
Proof.
  exact FinalRows.four.
Qed.

Theorem short_pair_law : ShortPairLaw.
Proof.
  exact FinalRows.no_early.
Qed.

Theorem two_steps_law : TwoStepsLaw.
Proof.
  exact FinalRows.two_steps.
Qed.

Theorem earliest_law : EarliestLaw.
Proof.
  exact FinalRows.earliest.
Qed.

Theorem changing_law : ChangingLaw.
Proof.
  exact FinalRows.changing.
Qed.
