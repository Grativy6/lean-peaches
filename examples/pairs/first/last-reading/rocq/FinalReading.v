From Stdlib Require Import Arith PeanoNat ZArith List Lia.
Require Columns PrimeLoad TurnLength LastFactor LateTie ThirdColumn HalfTurn FlatRoster DeeperRows.

Definition allN (p:nat->Prop) := forall n,p n.
Definition someN (p:nat->Prop) := exists n,p n.
Definition both (p q:Prop) := p /\ q.
Definition either (p q:Prop) := p \/ q.
Definition iffP (p q:Prop) := p <-> q.
Definition given (p q:Prop) := p -> q.
Definition deny (p:Prop) := ~p.
Definition eqN (a b:nat) := a=b.
Definition leN (a b:nat) := a<=b.
Definition ltN (a b:nat) := a<b.
Definition addN (a b:nat) := a+b.
Definition subN (a b:nat) := a-b.
Definition timesN (a b:nat) := a*b.
Definition powN (a b:nat) := a^b.
Definition divides := Nat.divide.
Definition isPrime := DeeperRows.prime.
Definition round := TurnLength.period.
Definition load := TurnLength.extra.
Definition voice := Columns.agrees.
Definition value m k n := Columns.Sums n k mod m.
Definition bin := FlatRoster.bin.
Definition halfMove := HalfTurn.move.
Definition rest := HalfTurn.rest.
Definition cost3 := ThirdColumn.bill3.
Definition remainder n d := n mod d.

Definition run : nat -> nat -> nat -> nat -> nat -> Prop :=
  fun m k d n w => allN (fun i => given (ltN i w) (voice m k d (addN n i)))
.

Definition tail : nat -> nat -> nat -> nat -> Prop :=
  fun m k d n => allN (fun x => given (leN n x) (voice m k d x))
.

Definition tricky : nat -> nat -> Prop :=
  fun m k => someN (fun n => someN (fun d =>
    both (run m k d n (subN k 1)) (deny (tail m k d n))))
.

Definition single : nat -> nat -> Prop :=
  fun p m => both (divides p m) (deny (divides (timesN p p) m))
.

Definition special : nat -> Prop :=
  fun m => either (single 2 m) (single 3 m)
.

Definition tiny : nat -> Prop :=
  fun m => someN (fun d => both (ltN d (timesN 6 m))
    (both (deny (divides m d)) (divides (timesN 6 m) (cost3 d))))
.

Definition works : nat -> nat -> Prop :=
  fun k w => allN (fun m => allN (fun n => allN (fun d =>
    given (run m k d n w) (tail m k d n))))
.

Definition ReadingLaw : Prop :=
  allN (fun m => allN (fun k => allN (fun d => allN (fun n =>
    iffP (voice m k d n) (eqN (value m k (addN n d)) (value m k n))))))
.

Definition ColumnLaw : Prop :=
  allN (fun m => allN (fun k => allN (fun d => allN (fun n =>
    iffP (run m k d n k) (allN (fun i => given (ltN 0 i) (given (leN i k) (divides m (bin d i)))))))))
.

Definition ProductLaw : Prop :=
  allN (fun m => allN (fun k => allN (fun x => given (ltN 0 m) (given (ltN 0 k)
    (iffP (divides (load m k) x) (allN (fun p => allN (fun j =>
      given (isPrime p) (given (divides p m) (given (leN (powN p j) k) (divides (powN p j) x)))))))))))
.

Definition TurnLaw : Prop :=
  allN (fun m => allN (fun k => allN (fun d => allN (fun n =>
    both (iffP (run m k d n k) (divides (round m k) d))
         (iffP (tail m k d n) (divides (round m k) d))))))
.

Definition LeastLaw : Prop :=
  allN (fun m => allN (fun k => allN (fun n => given (ltN 0 m)
    (both (both (ltN 0 (round m k)) (tail m k (round m k) n))
          (allN (fun d => given (both (ltN 0 d) (tail m k d n)) (leN (round m k) d)))))))
.

Definition UniformLaw : Prop :=
  allN (fun k => allN (fun w => iffP (works k w) (leN k w)))
.

Definition LastLaw : Prop :=
  allN (fun m => allN (fun k => allN (fun n => allN (fun d =>
    given (ltN 0 k) (given (run m k d n (subN k 1))
      (iffP (voice m k d (addN n (subN k 1))) (divides m d)))))))
.

Definition TailLaw : Prop :=
  allN (fun m => allN (fun k => allN (fun a => allN (fun b =>
    given (ltN 0 m) (given (tricky m k)
      (someN (fun n => someN (fun d => both (leN a n) (both (leN b d)
        (both (run m k d n (subN k 1)) (deny (tail m k d n))))))))))))
.

Definition SmallLaw : Prop :=
  allN (fun m => allN (fun k => given (ltN 0 m)
    (given (either (eqN k 1) (eqN k 2)) (iffP (tricky m k) (ltN 1 m)))))
.

Definition ThreeLaw : Prop :=
  allN (fun m => given (ltN 0 m) (iffP (tricky m 3) (tiny m)))
.

Definition FactorLaw : Prop :=
  allN (fun m => allN (fun k => given (ltN 0 m) (given (leN 4 k)
    (iffP (tricky m k) (special m)))))
.

Definition HalfLaw : Prop :=
  allN (fun m => allN (fun k => allN (fun n =>
    given (ltN 0 m) (given (divides 2 m) (given (ltN 0 k)
      (iffP (voice m k (halfMove m k) n) (eqN (value 2 (rest k) n) 0)))))))
.

Definition LongestLaw : Prop :=
  allN (fun m => allN (fun k => allN (fun t =>
    given (ltN 0 m) (given (divides 2 m) (given (ltN 0 k)
      (iffP (someN (fun n => run m k (halfMove m k) n t)) (leN t (rest k))))))))
.

Definition OddLaw : Prop :=
  allN (fun m => allN (fun n => given (ltN 0 m) (given (divides 2 m)
    (iffP (voice m 17 (halfMove m 17) n) (eqN (remainder n 2) 1)))))
.

Definition ExampleLaw : Prop :=
  both (eqN (round 42 17) (timesN 42 1008))
    (both (run 42 17 1568 0 16) (deny (voice 42 17 1568 16)))
.

Definition ControlLaw : Prop :=
  both (tricky 4 3) (both (deny (tricky 4 4))
    (both (tricky 12 5) (deny (tricky 36 5))))
.

Definition sufficesAt : nat -> nat -> nat -> Prop :=
  fun m k w => allN (fun n => allN (fun d => given (run m k d n w) (tail m k d n)))
.

Definition CompareLaw : Prop :=
  allN (fun w => both (iffP (sufficesAt 12 5 w) (leN 5 w))
    (iffP (sufficesAt 36 5 w) (leN 4 w)))
.

Theorem reading_law : ReadingLaw.
Proof. intros m k d n. exact (Columns.modulo m _ _). Qed.
Theorem column_law : ColumnLaw.
Proof.
  intros m k d n. unfold iffP.
  split.
  - intros H i P L. exact (proj1 (Columns.complete m k d n) H i (conj P L)).
  - intro G. apply Columns.complete. intros i [A B]. exact (G i A B).
Qed.
Theorem product_law : ProductLaw.
Proof. intros m k x _ K. exact (TurnLength.prime_bill m k x K). Qed.
Theorem turn_law : TurnLaw.
Proof.
  intros m k d n. split.
  - exact (TurnLength.window_test m k d n).
  - exact (TurnLength.tail_test m k d n).
Qed.
Theorem least_law : LeastLaw.
Proof.
  intros m k n P. split.
  - split;[exact (TurnLength.period_pos m k P)|].
    exact (proj2 (TurnLength.tail_test m k _ n) (Nat.divide_refl _)).
  - intros d [D H]. exact (Nat.divide_pos_le _ _ D (proj1 (TurnLength.tail_test m k d n) H)).
Qed.
Theorem uniform_law : UniformLaw.
Proof. exact LateTie.uniform. Qed.
Theorem last_law : LastLaw.
Proof. exact LateTie.first_miss. Qed.
Theorem tail_law : TailLaw.
Proof. exact LateTie.late. Qed.
Theorem small_law : SmallLaw.
Proof. exact LateTie.small. Qed.
Theorem three_law : ThreeLaw.
Proof. exact ThirdColumn.iff_three. Qed.
Theorem factor_law : FactorLaw.
Proof. exact LateTie.iff_last. Qed.
Theorem half_law : HalfLaw.
Proof. exact HalfTurn.detects. Qed.
Theorem longest_law : LongestLaw.
Proof. exact HalfTurn.longest. Qed.
Theorem odd_law : OddLaw.
Proof. exact HalfTurn.seventeen. Qed.
Theorem example_law : ExampleLaw.
Proof. split;[vm_compute;reflexivity|exact LateTie.worked]. Qed.
Theorem control_law : ControlLaw.
Proof.
  split;[exact LateTie.exception|].
  change (~LastFactor.sharp 4 4 /\ LastFactor.sharp 12 5 /\ ~LastFactor.sharp 36 5).
  rewrite (LateTie.iff_last 4 4),(LateTie.iff_last 12 5),(LateTie.iff_last 36 5) by lia.
  unfold LastFactor.special,LastFactor.once. rewrite <- !Nat.Lcm0.mod_divide.
  vm_compute;intuition discriminate.
Qed.

Theorem compare_law : CompareLaw.
Proof.
  intro w. destruct (proj2 (proj2 control_law)) as [A B].
  split;split.
  - intros H. destruct (le_dec 5 w) as [L|L];[assumption|exfalso].
    destruct A as (n&d&yes&no). apply no,H. intros i I. apply yes. unfold ltN in *;unfold subN;lia.
  - intro L. exact (proj2 (uniform_law 5 w) L 12).
  - intros H. destruct (le_dec 4 w);[assumption|exfalso].
    pose proof (H 12 16) as E.
    assert (W:run 36 5 16 12 w).
    { intros i I. unfold ltN in I.
      assert (T:i=0 \/ i=1 \/ i=2) by lia.
      apply (proj2 (reading_law 36 5 16 (addN 12 i))).
      destruct T as [->|[->| ->]];vm_compute;reflexivity. }
    pose proof (proj1 (reading_law 36 5 16 15) (E W 15 ltac:(unfold leN;lia))) as bad.
    vm_compute in bad. discriminate.
  - intros L n d H. unfold leN in L.
    assert (W:run 36 5 d n (subN 5 1)) by
      (intros i I; apply H;unfold ltN,subN in *;lia).
    apply (proj2 (turn_law 36 5 d n)).
    destruct (Nat.eq_dec (d mod (round 36 5)) 0) as [D|D].
    + now apply Nat.Lcm0.mod_divide.
    + exfalso. apply B. exists n,d. split;[assumption|]. intro T.
      apply D,Nat.Lcm0.mod_divide. exact (proj1 (proj2 (turn_law _ _ _ _)) T).
Qed.
