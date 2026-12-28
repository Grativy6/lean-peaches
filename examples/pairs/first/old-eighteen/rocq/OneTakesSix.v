From Stdlib Require Import List Arith.
Require DeeperRows RowScale AllExponents FiniteDivisors FixedDivisors SixDivisors AtEachEnd WrongSix ReadPrices.
Local Open Scope nat_scope.
Definition Names := list nat.
Definition allN (p:nat->Prop) := forall i,p i.
Definition someN (p:nat->Prop) := exists i,p i.
Definition allL (p:Names->Prop) := forall xs,p xs.
Definition someL (p:Names->Prop) := exists xs,p xs.
Definition given (p q:Prop) := p->q.
Definition both (p q:Prop) := p /\ q.
Definition iffP (p q:Prop) := p <-> q.
Definition eqN (x y:nat) := x=y.
Definition leN (x y:nat) := x<=y.
Definition ltN (x y:nat) := x<y.
Definition either (p q:Prop) := p \/ q.
Definition neN (x y:nat) := x<>y.
Definition addN (x y:nat) := x+y.
Definition mulN (x y:nat) := x*y.
Definition power (k:nat) := 2^k.
Definition len := @length nat.
Definition nodup := @NoDup nat.
Definition containsN := @In nat.
Definition rangeN := seq 0.
Definition nilN := @nil nat.
Definition consN := @cons nat.
Definition negP (p:Prop) := ~p.
Definition remN := Nat.modulo.
Definition prime := DeeperRows.prime.
Definition divides := Nat.divide.
Definition period := RowScale.common.
Definition count (n:nat) := RowScale.ways n 16.
Definition pascal (n:nat) := RowScale.ways n 16.
Definition firstMod := AtEachEnd.firstMod.
Definition Plan := SixDivisors.quiz.
Definition allT (p:Plan->Prop) := forall t,p t.
Definition someT (p:Plan->Prop) := exists t,p t.
Definition ask := SixDivisors.ask.
Definition done := SixDivisors.done.
Definition reply := SixDivisors.answer.
Definition depth := SixDivisors.depth.
Definition used d b (t:Plan) := In d (SixDivisors.path b t).

Definition old : nat -> Prop :=
  fun r => either (leN r 16) (eqN r 32)
.

Definition passes : nat -> nat -> Prop :=
  fun m b => someN (fun n => allN (fun q =>
    given (prime q) (given (ltN 16 q)
      (given (eqN (remN (power m) q) (remN 1 q))
        (eqN (remN (count n) q) (remN (power b) q))))))
.

Definition tight : nat -> Prop :=
  fun m => allN (fun b => given (passes m b) (old (remN b m)))
.

Definition realized : nat -> nat -> Prop :=
  fun m r => someN (fun n => someN (fun b =>
    both (eqN (count n) (power b)) (eqN (remN b m) r)))
.

Definition valid : nat -> Plan -> Prop :=
  fun m t => allN (fun b => given (passes m b) (eqN (reply b t) (remN b m)))
.

Definition alike : nat -> nat -> nat -> Prop :=
  fun b c h => allN (fun d =>
    given (leN d h) (iffP (divides d b) (divides d c)))
.

Definition certain : nat -> nat -> Prop :=
  fun m h => allN (fun b => allN (fun c =>
    given (passes m b) (given (passes m c)
      (given (alike b c h) (eqN (remN b m) (remN c m))))))
.

Definition fixed : nat -> Names -> Prop :=
  fun m xs => allN (fun b => allN (fun c =>
    given (passes m b) (given (passes m c)
      (given (allN (fun d => given (containsN d xs) (iffP (divides d b) (divides d c))))
        (eqN (remN b m) (remN c m))))))
.

Definition treeBudget : nat -> nat -> Prop :=
  fun m k => someT (fun t => both (valid m t) (leN (depth t) k))
.

Definition listBudget : nat -> nat -> Prop :=
  fun m k => someL (fun xs => both (fixed m xs) (leN (len xs) k))
.

Definition guide : Plan :=
  ask 2
    (ask 4
      (ask 8
        (ask 16 (ask 32 (ask 3 (done 0) (done 32)) (done 16)) (done 8))
        (ask 3 (done 12) (done 4)))
      (ask 3 (done 6) (ask 5 (done 10) (ask 7 (done 14) (done 2)))))
    (ask 3
      (ask 9 (done 9) (ask 5 (done 15) (done 3)))
      (ask 5 (done 5) (ask 7 (done 7) (ask 11 (done 11) (ask 13 (done 13) (done 1))))))
.

Definition axes : Names :=
  consN 2 (consN 3 (consN 4 (consN 5 (consN 7 (consN 8 (consN 9 (consN 11 (consN 13 (consN 16 (consN 32 nilN))))))))))
.

Definition firstSix : Names :=
  consN 2 (consN 3 (consN 5 (consN 7 (consN 11 (consN 13 nilN)))))
.

Definition counter : nat :=
  addN (period 16) 32
.

Definition needs : nat -> Prop :=
  fun m => divides firstMod m
.

Definition StandardLaw : Prop :=
  allN (fun n =>
    eqN (count n) (pascal n))
.

Definition ExactLaw : Prop :=
  allN (fun m => allN (fun r => given (tight m) (
    given (ltN 32 m) (
    iffP (realized m r) (old r)))))
.

Definition PeriodsLaw : Prop :=
  both (tight (period 16)) (both (tight (period 32)) (tight (period 100)))
.

Definition RangeLabelsLaw : Prop :=
  allN (fun n => allN (fun r => given (both (leN 16 n) (leN n 100)) (
    given (either (eqN n 16) (leN 32 n)) (
    iffP (realized (period n) r) (old r)))))
.

Definition RealCountLaw : Prop :=
  allN (fun n => allN (fun b => given (eqN (pascal n) (power b)) (
    old (remN b (period 32)))))
.

Definition BasisLaw : Prop :=
  eqN firstMod (mulN 32 (mulN 9 (mulN 5 (mulN 7 (mulN 11 13)))))
.

Definition PairLaw : Prop :=
  allN (fun m => allN (fun x => allN (fun p =>
    allN (fun h => given (ltN 32 m) (given (ltN 0 x) (
    given (prime p) (given (old x) (given (old (mulN x p)) (
    given (divides x m) (given (negP (divides (mulN x p) m)) (
    someN (fun y => both (passes m x) (both (passes m y)
      (both (eqN (remN x m) x) (both (eqN (remN y m) (mulN x p)) (alike x y h))))))))))))))))
.

Definition NecessaryLaw : Prop :=
  allN (fun m => allN (fun h => given (ltN 32 m) (
    given (certain m h) (
    needs m))))
.

Definition CharacterLaw : Prop :=
  allN (fun m => given (ltN 32 m) (given (tight m) (
    iffP (someN (fun h => certain m h)) (needs m))))
.

Definition AdaptiveLaw : Prop :=
  allN (fun m => allN (fun k => given (ltN 32 m) (
    given (tight m) (
    iffP (treeBudget m k) (both (needs m) (leN 6 k))))))
.

Definition FixedLaw : Prop :=
  allN (fun m => allN (fun k => given (ltN 32 m) (
    given (tight m) (
    iffP (listBudget m k) (both (needs m) (leN 11 k))))))
.

Definition EndpointsLaw : Prop :=
  allN (fun n => allN (fun k => given (both (leN 16 n) (leN n 100)) (
    both (iffP (treeBudget (period n) k) (both (leN 32 n) (leN 6 k)))
      (iffP (listBudget (period n) k) (both (leN 32 n) (leN 11 k))))))
.

Definition SmallestLaw : Prop :=
  allN (fun m => given (ltN 32 m) (given (someT (fun t => valid m t)) (
    leN firstMod m)))
.

Definition FirstWorksLaw : Prop :=
  treeBudget firstMod 6
.

Definition RouteLaw : Prop :=
  allN (fun m => allT (fun t => allN (fun d =>
    given (ltN 32 m) (given (valid m t) (given (containsN d firstSix) (
    used d 1 t))))))
.

Definition CompulsoryLaw : Prop :=
  allN (fun m => allL (fun xs => allN (fun d =>
    given (ltN 32 m) (given (fixed m xs) (given (containsN d axes) (
    containsN d xs))))))
.

Definition GuideLaw : Prop :=
  both (valid (period 100) guide) (both (eqN (depth guide) 6)
    (both (fixed (period 100) axes) (eqN (len axes) 11)))
.

Definition PricesLaw : Prop :=
  both (allT (fun t => given (valid (period 100) t) (leN 6 (depth t))))
    (allL (fun xs => given (fixed (period 100) xs) (leN 11 (len xs))))
.

Definition NoBoundLaw : Prop :=
  allN (fun h =>
    negP (certain (period 16) h))
.

Definition TrapLaw : Prop :=
  both (passes (period 16) 16) (both (passes (period 16) counter)
    (both (eqN (remN 16 (period 16)) 16) (both (eqN (remN counter (period 16)) 32)
      (both (eqN (reply 16 guide) 16) (eqN (reply counter guide) 16)))))
.

Definition TieLaw : Prop :=
  both (alike 16 counter 106) (negP (iffP (divides 107 16) (divides 107 counter)))
.

Definition OutlierLaw : Prop :=
  both (eqN (reply 17 guide) 1) (negP (passes (period 100) 17))
.

Theorem standard_law : StandardLaw.
Proof.
  intro n;reflexivity.
Qed.

Theorem exact_law : ExactLaw.
Proof.
  exact AllExponents.exact_residues.
Qed.

Theorem periods_law : PeriodsLaw.
Proof.
  exact AllExponents.certified.
Qed.

Theorem range_labels_law : RangeLabelsLaw.
Proof.
  exact ReadPrices.realize_period.
Qed.

Theorem real_count_law : RealCountLaw.
Proof.
  exact ReadPrices.all_exp.
Qed.

Theorem basis_law : BasisLaw.
Proof.
  exact ReadPrices.identity.
Qed.

Theorem pair_law : PairLaw.
Proof.
  exact FiniteDivisors.collision.
Qed.

Theorem necessary_law : NecessaryLaw.
Proof.
  exact ReadPrices.stopped.
Qed.

Theorem character_law : CharacterLaw.
Proof.
  exact ReadPrices.through.
Qed.

Theorem adaptive_law : AdaptiveLaw.
Proof.
  exact ReadPrices.read_fork.
Qed.

Theorem fixed_law : FixedLaw.
Proof.
  exact ReadPrices.read_fixed.
Qed.

Theorem endpoints_law : EndpointsLaw.
Proof.
  exact AtEachEnd.interval.
Qed.

Theorem smallest_law : SmallestLaw.
Proof.
  exact AtEachEnd.smallest.
Qed.

Theorem first_works_law : FirstWorksLaw.
Proof.
  exact AtEachEnd.first_works.
Qed.

Theorem route_law : RouteLaw.
Proof.
  exact ReadPrices.necessary_q.
Qed.

Theorem compulsory_law : CompulsoryLaw.
Proof.
  exact ReadPrices.necessary_d.
Qed.

Theorem guide_law : GuideLaw.
Proof.
  exact (conj WrongSix.valid_six (conj (proj1 SixDivisors.table) (conj WrongSix.enough_list eq_refl))).
Qed.

Theorem prices_law : PricesLaw.
Proof.
  exact (conj WrongSix.five_fails WrongSix.list_lower).
Qed.

Theorem no_bound_law : NoBoundLaw.
Proof.
  exact ReadPrices.locked.
Qed.

Theorem trap_law : TrapLaw.
Proof.
  exact WrongSix.trouble.
Qed.

Theorem tie_law : TieLaw.
Proof.
  exact WrongSix.last_tie.
Qed.

Theorem outlier_law : OutlierLaw.
Proof.
  exact WrongSix.fake.
Qed.
