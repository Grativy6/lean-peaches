From Stdlib Require Import List Arith.
Require FlatRoster DeeperRows FirstCatch PrimeWalk ColumnRead SixAddresses MenuBounds
  BlockReader TwoInRange RepeatedSwap HandleTerms.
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
Definition subN := Nat.sub.
Definition divN := Nat.div.
Definition gcdN := Nat.gcd.
Definition bin := FlatRoster.bin.
Definition prime := DeeperRows.prime.
Definition divides := Nat.divide.
Definition tally := PrimeWalk.pi.
Definition afterN := PrimeWalk.after.
Definition stopAt := MenuBounds.boundary.
Definition riseAt := RepeatedSwap.rim.
Definition menu := RepeatedSwap.route.
Definition eqL (l r:Names) := l=r.
Definition branch (x y a b:nat) := if x<=?y then a else b.
Definition Sender := nat->nat.
Definition Rule := nat->nat->nat.
Definition someF (p:Sender->Prop) := exists f,p f.
Definition someD (p:Rule->Prop) := exists d,p d.
Definition nextN := S.

Definition site : nat -> nat -> nat :=
  fun n p => nextN (subN n p)
.

Definition test : nat -> nat -> nat -> nat :=
  fun n g i => gcdN g (bin n i)
.

Definition prior : nat -> nat -> nat -> nat :=
  fun n p g => test n g (subN n p)
.

Definition later : nat -> nat -> nat -> nat :=
  fun n p g => test n g (site n p)
.

Definition gain : nat -> nat -> nat -> nat :=
  fun n p g => divN (later n p g) (gcdN (prior n p g) (later n p g))
.

Definition shortRow : nat -> nat -> Prop :=
  fun n p => both (prime p) (both (leN p n) (ltN (site n p) p))
.

Definition caseOK : nat -> nat -> nat -> Prop :=
  fun n p g => both (shortRow n p) (divides p g)
.

Definition clear : nat -> nat -> nat -> Prop :=
  fun n p g => eqN (prior n p g) 1
.

Definition listed : Names -> Sender -> Names -> Prop :=
  fun l t r => allN (fun i => given (containsN i l) (containsN (t i) r))
.

Definition correct : nat -> nat -> nat -> nat -> Sender -> Rule -> Prop :=
  fun n p g i t d => both (ltN 0 i) (both (ltN i n) (eqN (d (t i) (test n g i)) p))
.

Definition useSite : nat -> Sender -> Sender -> Rule -> Names -> Prop :=
  fun v f t d l => allN (fun n => allN (fun p => allN (fun g =>
    given (caseOK n p g) (given (leN (site n p) v) (given (clear n p g)
      (both (containsN (f (site n p)) l) (correct n p g (f (site n p)) t d)))))))
.

Definition onList : nat -> Names -> nat -> Prop :=
  fun v l c => someF (fun f => someF (fun t => someD (fun d => someL (fun r =>
    both (leN (len r) c) (both (listed l t r) (useSite v f t d l))))))
.

Definition fullCase : nat -> Names -> nat -> Prop :=
  fun v l c => someF (fun t => someD (fun d => someL (fun r =>
    both (leN (len r) c) (both (listed l t r)
      (allN (fun n => allN (fun p => allN (fun g =>
        given (caseOK n p g) (given (leN (site n p) v) (given (clear n p g)
          (someN (fun i => both (containsN i l) (correct n p g i t d)))))))))))))
.

Definition feasible : nat -> nat -> nat -> Prop :=
  fun v b c => someF (fun f => someF (fun t => someD (fun d => someL (fun l => someL (fun r =>
    both (leN (len l) b) (both (leN (len r) c)
      (both (listed l t r) (useSite v f t d l))))))))
.

Definition firstList : Names :=
  consN 1 (consN 3 (consN 6 (consN 12 (consN 18 (consN 28 nilN)))))
.

Definition secondList : Names :=
  consN 1 (consN 2 (consN 6 (consN 12 (consN 18 (consN 28 nilN)))))
.

Definition floorN : nat -> nat :=
  fun v => branch v 1 v (branch v 3 2 (addN 2 (divN (tally v) 2)))
.

Definition bounds : nat -> nat -> nat -> Prop :=
  fun v b c => both (leN (floorN v) b)
    (given (ltN 0 v) (both (leN 1 c) (leN (addN (tally v) 1) (addN b c))))
.

Definition between : nat -> nat -> Prop :=
  fun v j => both (leN (riseAt j) v) (ltN v (stopAt j))
.

Definition EarliestLaw : Prop :=
  allN (fun n => allN (fun p => allN (fun g =>
    given (caseOK n p g) (
    both (ltN 0 (site n p)) (both (ltN (site n p) n)
    (both (divides p (later n p g)) (allN (fun i => given (ltN 0 i) (given (ltN i n)
      (given (divides p (test n g i)) (leN (site n p) i)))))))))))
.

Definition CatchLaw : Prop :=
  allN (fun n => allN (fun p => allN (fun g =>
    given (caseOK n p g) (
    eqN (gain n p g) p))))
.

Definition DetectLaw : Prop :=
  allN (fun n => allN (fun p => allN (fun g =>
    given (shortRow n p) (
    eqN (gain n p g) (gcdN g p)))))
.

Definition BoundaryLaw : Prop :=
  allN (fun p => allN (fun i => allN (fun g =>
    given (prime p) (given (ltN i (subN (mulN 2 p) 1)) (
    negP (divides p (test (subN (mulN 2 p) 1) g i)))))))
.

Definition SameHandleLaw : Prop :=
  both (eqN (test 12 77 5) 11) (both (eqN (test 12 77 6) 77)
    (both (eqN (test 16 77 5) 7) (eqN (test 16 77 6) 77)))
.

Definition CollisionLaw : Prop :=
  both (clear 7 7 77) (both (clear 18 11 77)
    (both (eqN (test 7 77 1) 7) (eqN (test 18 77 12) 7)))
.

Definition BothPlansLaw : Prop :=
  both (eqN (len firstList) 6) (both (eqN (len secondList) 6)
    (both (onList 23 firstList 5) (onList 23 secondList 4)))
.

Definition FirstLaw : Prop :=
  allN (fun c =>
    iffP (fullCase 23 firstList c) (leN 5 c))
.

Definition SwapLaw : Prop :=
  allN (fun c =>
    iffP (fullCase 23 secondList c) (leN 4 c))
.

Definition OriginalTradeLaw : Prop :=
  allN (fun b => allN (fun c =>
    iffP (feasible 23 b c) (both (leN 6 b) (both (leN 1 c) (leN 10 (addN b c))))))
.

Definition NextPairLaw : Prop :=
  allN (fun s => given (leN 6 s) (
    leN (afterN (afterN s)) (mulN 2 s)))
.

Definition AllRangesLaw : Prop :=
  allN (fun v => allN (fun b => allN (fun c =>
    iffP (feasible v b c) (bounds v b c))))
.

Definition StagesLaw : Prop :=
  allN (fun j =>
    both (eqN (stopAt 0) 7) (both (eqN (stopAt (nextN j)) (afterN (afterN (stopAt j))))
    (both (eqN (riseAt 0) 4) (eqN (riseAt (nextN j)) (stopAt j)))))
.

Definition MenusLaw : Prop :=
  allN (fun a => allN (fun j =>
    both (eqL (menu a 0) (consN 1 (consN a (consN 6 nilN))))
    (both (eqL (menu a (nextN j)) (consN (subN (stopAt (nextN j)) 1) (menu a j)))
      (eqN (len (menu a j)) (addN 3 j)))))
.

Definition ThresholdLaw : Prop :=
  allN (fun v => allN (fun j => given (between v j) (
    eqN (floorN v) (addN 3 j))))
.

Definition RecurrenceLaw : Prop :=
  allN (fun j => allN (fun v => allN (fun c =>
    given (between v j) (
    both (iffP (fullCase v (menu 3 j) c) (leN (addN j 2) c))
    (iffP (fullCase v (menu 2 j) c) (leN (addN j 1) c))))))
.

Theorem earliest_law : EarliestLaw.
Proof.
  exact FirstCatch.earliest.
Qed.

Theorem catch_law : CatchLaw.
Proof.
  exact FirstCatch.recover.
Qed.

Theorem detect_law : DetectLaw.
Proof.
  intros n p g h;exact (HandleTerms.detects n p g h).
Qed.

Theorem boundary_law : BoundaryLaw.
Proof.
  intros p i g h l;exact (HandleTerms.empty_band p i h l g).
Qed.

Theorem same_handle_law : SameHandleLaw.
Proof.
  exact HandleTerms.two_cases.
Qed.

Theorem collision_law : CollisionLaw.
Proof.
  exact HandleTerms.one_value.
Qed.

Theorem both_plans_law : BothPlansLaw.
Proof.
  exact (conj eq_refl (conj eq_refl (conj (HandleTerms.ready_full true) (HandleTerms.ready_full false)))).
Qed.

Theorem first_law : FirstLaw.
Proof.
  exact SixAddresses.greedy_price.
Qed.

Theorem swap_law : SwapLaw.
Proof.
  exact SixAddresses.swap_price.
Qed.

Theorem original_trade_law : OriginalTradeLaw.
Proof.
  intros b c. pose proof (TwoInRange.all_ranges 23 b c) as T.
  change (feasible 23 b c <-> 6<=b /\ (0<23 -> 1<=c /\ 10<=b+c)) in T.
  split.
  - intro h. destruct (proj1 T h) as [a k].
    exact (conj a (k (Nat.lt_0_succ 22))).
  - intros [a k]. apply T;split;[exact a|intro;exact k].
Qed.

Theorem next_pair_law : NextPairLaw.
Proof.
  exact TwoInRange.double.
Qed.

Theorem all_ranges_law : AllRangesLaw.
Proof.
  exact TwoInRange.all_ranges.
Qed.

Theorem stages_law : StagesLaw.
Proof.
  exact HandleTerms.start_rule.
Qed.

Theorem menus_law : MenusLaw.
Proof.
  intros a j;exact (conj eq_refl (conj eq_refl (RepeatedSwap.exact_length a j))).
Qed.

Theorem threshold_law : ThresholdLaw.
Proof.
  intros v j [a b];exact (RepeatedSwap.threshold v j a b).
Qed.

Theorem recurrence_law : RecurrenceLaw.
Proof.
  intros j v c [a b];exact (HandleTerms.general_swap j v c a b).
Qed.
