From Stdlib Require Import Arith Lia.
Require Moves46 Echo46 Compare46 OnlyTen OneQuery SwitchQuery LastFour WidthCounts.
Open Scope nat_scope.
Definition allN (f:nat->Prop) := forall i,f i.
Definition given (p q:Prop) := p->q.
Definition both (p q:Prop) := p /\ q.
Definition either (p q:Prop) := p \/ q.
Definition deny (p:Prop) := ~p.
Definition iffP (p q:Prop) := p<->q.
Definition eqN (i j:nat) := i=j.
Definition leN (i j:nat) := i<=j.
Definition ltN (i j:nat) := i<j.
Definition pick i j (x y:nat) := if i=?j then x else y.
Definition plus (i j:nat) := i+j.
Definition times (i j:nat) := i*j.
Definition sub (i j:nat) := i-j.
Definition scale (t:nat) := 2^t.
Definition rows := Moves46.rows.
Definition visible := OneQuery.visible.
Definition sizeAt d w N c := WidthCounts.positions 46 w d N c.

Definition moves : nat -> nat :=
  fun d => pick d 8 8 (pick d 9 11 (pick d 10 13 (pick d 11 11 15)))
.

Definition rest : nat -> nat :=
  fun t => plus (plus (plus (plus (times 8 (scale (sub t 2))) (times 10 (scale (sub t 3))))
    (times 11 (scale (sub t 4)))) (times 4 (scale (sub t 5)))) (times 4 (scale (sub t 6)))
.

Definition tally : nat -> nat -> nat :=
  fun d t => rows d (plus (sub d 1) t)
.

Definition level : nat -> nat :=
  fun t => pick t 1 8 (pick t 2 10 (pick t 3 11 (pick t 4 4 (pick t 5 4 0))))
.

Definition silent : nat -> Prop :=
  fun d => eqN (plus (times 2 (rows d (sub d 1))) (rows d (plus d 1))) (times 3 (rows d d))
.

Definition single : nat -> nat -> nat -> Prop :=
  fun N w r => allN (fun d => allN (fun e => allN (fun t =>
    given (leN 8 d) (given (ltN d e) (iffP
      (both (eqN (tally d t) (tally e t)) (deny (visible d w N r))) (leN 12 d))))))
.

Definition MeaningLaw : Prop :=
  allN (fun d => allN (fun w => allN (fun N => allN (fun c =>
    iffP (sizeAt d w N c) (eqN (rows d w) c)))))
.

Definition ThreeLaw : Prop :=
  allN (fun d => given (leN 16 d) (silent d))
.

Definition QuietLaw : Prop :=
  allN (fun d => iffP (silent d) (either (both (leN 1 d) (leN d 4)) (leN 8 d)))
.

Definition SweepLaw : Prop :=
  allN (fun d => given (leN 8 d) (allN (fun t =>
    eqN (tally d t) (plus (times (moves d) (scale t)) (rest t)))))
.

Definition TripleLaw : Prop :=
  allN (fun d => given (leN 8 d) (both (eqN (rows d (sub d 1)) (plus (moves d) 37))
    (both (eqN (rows d d) (plus (times 2 (moves d)) 37))
      (eqN (rows d (plus d 1)) (plus (times 4 (moves d)) 37)))))
.

Definition PulseLaw : Prop :=
  allN (fun d => given (leN 8 d) (allN (fun t =>
    eqN (plus (times 2 (tally d t)) (tally d (plus t 2)))
      (plus (times 3 (tally d (plus t 1))) (level t)))))
.

Definition RepeatLaw : Prop :=
  allN (fun d => allN (fun e => allN (fun t => given (leN 8 d) (given (ltN d e)
    (iffP (eqN (tally d t) (tally e t)) (either (leN 12 d) (both (eqN d 9) (eqN e 11))))))))
.

Definition NextLaw : Prop :=
  allN (fun d => given (leN 8 d) (allN (fun t =>
    iffP (eqN (tally d t) (tally (plus d 1) t)) (leN 12 d))))
.

Definition MatchLaw : Prop :=
  allN (fun u => allN (fun v => iffP (eqN (rows 9 u) (rows 11 v))
    (either (both (leN u 5) (eqN v u)) (both (leN 7 u) (eqN v (plus u 2))))))
.

Definition EdgeLaw : Prop :=
  allN (fun w => iffP (eqN (rows 9 w) (rows 11 (plus w 2))) (leN 7 w))
.

Definition AloneLaw : Prop :=
  both (eqN (rows 9 6) 42) (allN (fun u =>
    iffP (allN (fun v => deny (eqN (rows 9 u) (rows 11 v)))) (eqN u 6)))
.

Definition TenLaw : Prop :=
  allN (fun d => allN (fun N => iffP (visible d 6 N 10) (leN d 10)))
.

Definition LossLaw : Prop :=
  allN (fun N => allN (fun r =>
    iffP (both (visible 9 6 N r) (deny (visible 11 6 N r))) (eqN r 10)))
.

Definition RepairLaw : Prop :=
  allN (fun N => single N 6 10)
.

Definition UniqueLaw : Prop :=
  allN (fun w => allN (fun N => allN (fun r => given (leN w 6)
    (iffP (single N w r) (both (eqN w 6) (eqN r 10))))))
.

Definition DemoLaw : Prop :=
  both (eqN (rows 17 16) 52) (both (eqN (rows 17 17) 67) (eqN (rows 17 18) 97))
.

Definition second : nat -> nat -> nat -> Prop :=
  fun N w r => allN (fun d => allN (fun e => allN (fun t =>
    given (leN 8 d) (given (ltN d e) (iffP
      (both (eqN (tally d t) (tally e t)) (deny (visible e w N r))) (leN 12 d))))))
.

Definition EarlierLaw : Prop :=
  allN (fun N => allN (fun w => allN (fun r => iffP (single N w r)
    (both (visible 9 w N r) (deny (visible 12 w N r))))))
.

Definition LaterLaw : Prop :=
  allN (fun N => allN (fun w => allN (fun r => iffP (second N w r)
    (both (visible 11 w N r) (deny (visible 13 w N r))))))
.

Definition FourLaw : Prop :=
  allN (fun w => allN (fun N => allN (fun r => given (leN w 10) (iffP (second N w r)
    (both (eqN w 10) (either (eqN r 293) (either (eqN r 541)
      (either (eqN r 549) (eqN r 605)))))))))
.

Theorem meaning_law : MeaningLaw.
Proof.
  exact Moves46.meaning.
Qed.

Theorem three_law : ThreeLaw.
Proof.
  intros d h. apply (proj2 (Echo46.quiet d)). right. unfold leN in h. lia.
Qed.

Theorem quiet_law : QuietLaw.
Proof.
  exact Echo46.quiet.
Qed.

Theorem sweep_law : SweepLaw.
Proof.
  exact Moves46.all_widths.
Qed.

Theorem triple_law : TripleLaw.
Proof.
  exact Echo46.tri.
Qed.

Theorem pulse_law : PulseLaw.
Proof.
  intros d h t. pose proof (Echo46.histogram d t h) as K.
  rewrite <-!Nat.add_assoc in K. exact K.
Qed.

Theorem repeat_law : RepeatLaw.
Proof.
  exact Echo46.repeat_iff.
Qed.

Theorem next_law : NextLaw.
Proof.
  intros d h t. unfold iffP,eqN,tally,rows,plus,sub,leN in *.
  rewrite Echo46.repeat_iff by lia. lia.
Qed.

Theorem match_law : MatchLaw.
Proof.
  exact Compare46.match_all.
Qed.

Theorem edge_law : EdgeLaw.
Proof.
  exact Echo46.edge.
Qed.

Theorem alone_law : AloneLaw.
Proof.
  split;[reflexivity|exact Compare46.unmatched].
Qed.

Theorem ten_law : TenLaw.
Proof.
  exact OnlyTen.ten.
Qed.

Theorem loss_law : LossLaw.
Proof.
  exact OnlyTen.only_ten.
Qed.

Theorem repair_law : RepairLaw.
Proof.
  exact OneQuery.repair.
Qed.

Theorem unique_law : UniqueLaw.
Proof.
  exact OneQuery.unique_guard.
Qed.

Theorem demo_law : DemoLaw.
Proof.
  exact (Echo46.tri 17 ltac:(lia)).
Qed.

Theorem earlier_law : EarlierLaw.
Proof.
  exact SwitchQuery.earlier.
Qed.

Theorem later_law : LaterLaw.
Proof.
  exact SwitchQuery.later_test.
Qed.

Theorem four_law : FourLaw.
Proof.
  exact LastFour.exact_late.
Qed.
