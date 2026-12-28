From Stdlib Require Import List Arith ZArith Lia.
Require RowScale EvenWarning TwoCounters LiveStart BeforeAfter TwoPlans NameTheCut FixedOrFirst.
Local Open Scope nat_scope.
Definition allN (p:nat->Prop) := forall i,p i.
Definition given (p q:Prop) := p->q.
Definition both (p q:Prop) := p /\ q.
Definition iffP (p q:Prop) := p <-> q.
Definition eqN (x y:nat) := x=y.
Definition leN (x y:nat) := x<=y.
Definition ltN (x y:nat) := x<y.
Definition mulN (x y:nat) := x*y.
Definition subN (x y:nat) := x-y.
Definition addN (x y:nat) := x+y.
Definition remN := Nat.modulo.
Definition power (k:nat) := 2^k.
Definition flagUp (n:nat) := LiveStart.warning n 14.
Definition count (n:nat) := RowScale.ways n 14.
Definition collision (q g:nat) := TwoCounters.collision q (Z.of_nat g).
Definition run := FixedOrFirst.consecutive.
Definition fixed := FixedOrFirst.fixed.
Definition adapt := BeforeAfter.adaptive.
Definition announce := BeforeAfter.clear.
Definition chooseNote := BeforeAfter.early.
Definition can := BeforeAfter.cut.
Definition together := NameTheCut.possible.
Local Opaque LiveStart.warning.

Definition high : Prop :=
  allN (fun n => allN (fun b => given (leN 4098 b)
    (given (eqN (count n) (power b)) (collision 23 2))))
.

Definition sole : Prop :=
  allN (fun n => iffP (flagUp n) (eqN n 29))
.

Definition leastCost : (nat -> Prop) -> nat -> Prop :=
  fun game x => both (game x) (allN (fun d => given (game d) (leN x d)))
.

Definition ObservationLaw : Prop :=
  allN (fun i => allN (fun t =>
    iffP (eqN (remN (count (addN (addN 15 i) t)) 2) 1)
      (ltN (remN (addN i t) 16) 2)))
.

Definition SourceLaw : Prop :=
  given (high) (
    sole)
.

Definition FirstLaw : Prop :=
  given (high) (allN (fun d =>
    iffP (run d) (leN 14 d)))
.

Definition SelectedLaw : Prop :=
  given (high) (
    leastCost fixed 10)
.

Definition BranchLaw : Prop :=
  given (high) (
    leastCost adapt 8)
.

Definition BeforeLaw : Prop :=
  given (high) (
    leastCost chooseNote 5)
.

Definition RestrictedLaw : Prop :=
  given (high) (
    leastCost announce 8)
.

Definition ReverseLaw : Prop :=
  allN (fun d => given (chooseNote d) (
    sole))
.

Definition FiveLaw : Prop :=
  iffP (chooseNote 5) sole
.

Definition EveryCutLaw : Prop :=
  allN (fun r => allN (fun d => given (leN r 15) (
    iffP (can r d) (both sole (both (ltN r (mulN 2 d)) (ltN (subN 15 r) (mulN 2 d)))))))
.

Definition NamedLaw : Prop :=
  allN (fun l => allN (fun u => allN (fun d =>
    allN (fun m => given (leN l u) (given (leN u 15) (
    iffP (together l u d m) (both sole (both (ltN u (mulN 2 d))
      (both (ltN (subN 15 l) (mulN 2 d)) (ltN (subN u l) m))))))))))
.

Definition BestCutsLaw : Prop :=
  given (high) (allN (fun r => given (leN r 15) (
    iffP (can r 5) (both (leN 6 r) (leN r 9)))))
.

Definition LabelsLaw : Prop :=
  given (high) (allN (fun d => allN (fun m =>
    iffP (together 6 9 d m) (both (leN 5 d) (leN 4 m)))))
.

Theorem observation_law : ObservationLaw.
Proof.
  intros i t. pose proof (LiveStart.parity i t) as e.
  unfold LiveStart.actual,LiveStart.pulse,LiveStart.phase in e.
  unfold iffP,eqN,remN,count,addN,ltN. rewrite <-Nat.eqb_eq,<-Nat.ltb_lt;now rewrite e.
Qed.

Theorem source_law : SourceLaw.
Proof.
  exact EvenWarning.fourteen.
Qed.

Theorem first_law : FirstLaw.
Proof.
  intros h d. exact (iff_trans (FixedOrFirst.prefix d)
    (conj (fun x=>proj2 x) (fun x=>conj (source_law h) x))).
Qed.

Theorem selected_law : SelectedLaw.
Proof.
  intro h;split;[exact (FixedOrFirst.fixed_win (source_law h))|].
  intros d u;exact (proj2 (FixedOrFirst.fixed_min d u)).
Qed.

Theorem branch_law : BranchLaw.
Proof.
  intro h;split;[exact (TwoPlans.adaptive_win (source_law h))|].
  intros d u;exact (proj2 (TwoPlans.adaptive_min d u)).
Qed.

Theorem before_law : BeforeLaw.
Proof.
  intro h;split;[exact (proj2 (TwoPlans.early_price 5) (conj (source_law h) (le_n 5)))|].
  exact BeforeAfter.early_min.
Qed.

Theorem restricted_law : RestrictedLaw.
Proof.
  intro h;split;[exact (proj2 (TwoPlans.flag_price 8) (conj (source_law h) (le_n 8)))|].
  intros d u;exact (proj2 (proj1 (TwoPlans.flag_price d) u)).
Qed.

Theorem reverse_law : ReverseLaw.
Proof.
  intros d h;exact (proj1 (proj1 (TwoPlans.early_price d) h)).
Qed.

Theorem five_law : FiveLaw.
Proof.
  split;[exact (reverse_law 5)|intro h;exact (proj2 (TwoPlans.early_price 5) (conj h (le_n 5)))].
Qed.

Theorem every_cut_law : EveryCutLaw.
Proof.
  exact TwoPlans.all_cuts.
Qed.

Theorem named_law : NamedLaw.
Proof.
  exact NameTheCut.tag_price.
Qed.

Theorem best_cuts_law : BestCutsLaw.
Proof.
  intros h r v. change (BeforeAfter.cut r 5 <-> 6<=r /\ r<=9).
  rewrite (TwoPlans.all_cuts r 5 v). pose proof (source_law h) as only.
  change LiveStart.single in only. split;[intros [_ a];lia|intro a;split;[exact only|lia]].
Qed.

Theorem labels_law : LabelsLaw.
Proof.
  intros h d m. change (NameTheCut.possible 6 9 d m <-> 5<=d /\ 4<=m).
  rewrite (NameTheCut.tag_price 6 9 d m ltac:(lia) ltac:(lia)).
  split;[intros [_ a];lia|intro a;split;[exact (source_law h)|lia]].
Qed.
