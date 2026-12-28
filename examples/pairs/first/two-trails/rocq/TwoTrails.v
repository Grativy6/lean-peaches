From Stdlib Require Import Arith Bool List Lia.
Require Import TwoEndorsements Source17 Footprints HeldRecords FewRecords.
Require FourTrails Finding.
Import ListNotations.
Definition allG (p:graph->Prop) := forall g,p g.
Definition allL (p:list nat->Prop) := forall xs,p xs.
Definition allR (p:Result->Prop) := forall r,p r.
Definition allC (p:FourTrails.card->Prop) := forall c,p c.
Definition allT (p:Finding.reader->Prop) := forall t,p t.
Definition someN (p:nat->Prop) := exists i,p i.
Definition given (p q:Prop) := p -> q.
Definition deny (p:Prop) := ~p.
Definition leN (i j:nat) := i<=j.
Definition addN := Nat.add.
Definition eqB (a b:bool) := a=b.
Definition eqR (a b:Result) := a=b.
Definition member (i:nat) (xs:list nat) := In i xs.
Definition length (xs:list nat) := List.length xs.
Definition link (x:nat) (l:list nat) := x::l.
Definition empty : list nat := [].
Definition basis := FourTrails.vs.
Definition yesR := accepted.
Definition noR := refused.
Definition openR := unknown.
Definition agree := true.
Definition splitB := false.
Definition file := FourTrails.file.
Definition flag := FourTrails.answer.
Definition outcome := FourTrails.out.
Definition test := FourTrails.newTest.
Definition splitCase := FourTrails.dissent.
Definition ledger := FourTrails.ledger.
Definition lost := FourTrails.absent.
Definition traceAt c x l ok := FourTrails.rowAt c x=(l,ok).
Definition sharedGap := FourTrails.sharedGap.
Definition fork := FourTrails.fork.
Definition cycle := FourTrails.cycle.
Definition finiteAt := Source17.covers.
Definition viewed := Footprints.seen.
Definition finish := Footprints.done.
Definition reachable := Source17.reaches.
Definition resolved := Source17.closed.
Definition secondAt := Footprints.solve.
Definition holds := Footprints.tells.
Definition fixedBy := HeldRecords.forces.
Definition joined := HeldRecords.supplied.
Definition allRead := HeldRecords.full.
Definition roster := FewRecords.roster.
Definition underBudget := FewRecords.budget.
Definition price := FewRecords.least.
Definition closeBy := FewRecords.short.
Definition base := Finding.base.
Definition change := Finding.diverted.
Definition leaves := Finding.leaves.
Definition solves := Finding.solves.
Definition queries g t := length (Finding.trace g t).
Definition scan := Finding.scan.

Definition VisitLaw : Prop :=
  allG (fun g => allN (fun a => allL (fun vs => given (finiteAt g a vs)
    (allN (fun y => iffP (member y (viewed g (addN (length vs) 1) a)) (reachable g a y))))))
.

Definition ClosureLaw : Prop :=
  allG (fun g => allN (fun a => allL (fun vs => given (finiteAt g a vs)
    (iffP (eqB (finish g (addN (length vs) 1) a) agree) (resolved g a)))))
.

Definition SoundLaw : Prop :=
  allG (fun g => allN (fun a => allN (fun b => allL (fun vs =>
    given (finiteAt g a vs) (given (finiteAt g b vs) (allB (fun m => allR (fun r =>
    iffP (eqR (secondAt g m a b vs) r) (holds g m a b r)))))))))
.

Definition ReportsLaw : Prop :=
  allC (fun c => holds (file c) (flag c) 3 4 (outcome c))
.

Definition ValuesLaw : Prop :=
  both (eqR (outcome test) yesR) (both (eqR (outcome splitCase) noR)
    (both (eqR (outcome ledger) noR) (eqR (outcome lost) openR)))
.

Definition TrailsLaw : Prop :=
  both (allC (fun c => traceAt c 3 (link 3 (link 1 empty)) agree))
    (both (traceAt test 4 (link 4 (link 2 empty)) agree)
    (both (traceAt splitCase 4 (link 4 (link 2 empty)) agree)
    (both (traceAt ledger 4 (link 4 (link 5 (link 3 (link 1 empty)))) agree)
          (traceAt lost 4 (link 4 (link 6 empty)) splitB))))
.

Definition ForkLaw : Prop :=
  both (eqR (secondAt sharedGap agree 3 4 basis) noR)
    (both (eqR (secondAt fork agree 3 4 basis) yesR)
          (eqR (secondAt cycle agree 3 4 basis) openR))
.

Definition WithdrawLaw : Prop :=
  allG (fun g => allB (fun m => allN (fun a => allN (fun b => allL (fun us =>
    iffP (fixedBy g m a b us noR) (either (eqB m splitB) (joined g a b us)))))))
.

Definition ConfirmLaw : Prop :=
  allG (fun g => allB (fun m => allN (fun a => allN (fun b => allL (fun us =>
    iffP (fixedBy g m a b us yesR) (both (holds g m a b yesR) (allRead g a b us)))))))
.

Definition OpenLaw : Prop :=
  allG (fun g => allB (fun m => allN (fun a => allN (fun b => allL (fun us =>
    iffP (fixedBy g m a b us openR) (both (holds g m a b openR) (allRead g a b us)))))))
.

Definition DistanceLaw : Prop :=
  allG (fun g => allB (fun m => allN (fun a => allN (fun b => allN (fun k =>
    iffP (underBudget g m a b noR k) (either (eqB m splitB) (closeBy g a b k)))))))
.

Definition AllLaw : Prop :=
  allG (fun g => allB (fun m => allN (fun a => allN (fun b => allR (fun r =>
    allL (fun vs => given (holds g m a b r) (given (deny (eqR r noR))
       (given (roster g a b vs) (price g m a b r (length vs))))))))))
.

Definition DisagreeLaw : Prop :=
  allG (fun g => allN (fun a => allN (fun b => price g splitB a b noR 0)))
.

Definition FreshLaw : Prop :=
  price (file test) agree 3 4 yesR 4
.

Definition CopyLaw : Prop :=
  price (file ledger) agree 3 4 noR 2
.

Definition MissingLaw : Prop :=
  price (file lost) agree 3 4 openR 4
.

Definition ReceiptLaw : Prop :=
  fixedBy (file ledger) agree 3 4 (link 4 (link 5 empty)) noR
.

Definition CleanLaw : Prop :=
  allN (fun n => holds (base n) agree 0 1 yesR)
.

Definition DiversionLaw : Prop :=
  allN (fun n => allN (fun i => given (member i (leaves n))
    (price (change n i) agree 0 1 noR 2)))
.

Definition SearchLaw : Prop :=
  allN (fun n => allT (fun t => given (solves n t)
    (someN (fun i => both (member i (leaves n)) (leN (addN n 1) (queries (change n i) t))))))
.

Definition ScanLaw : Prop :=
  allN (fun n => both (solves n (scan (leaves n)))
    (allG (fun g => leN (queries g (scan (leaves n))) (addN n 1))))
.

Theorem visit_law : VisitLaw.
Proof.
  exact Footprints.reaches_all.
Qed.

Theorem closure_law : ClosureLaw.
Proof.
  exact Footprints.closes_all.
Qed.

Theorem sound_law : SoundLaw.
Proof.
  exact Footprints.correct.
Qed.

Theorem reports_law : ReportsLaw.
Proof.
  exact FourTrails.record.
Qed.

Theorem values_law : ValuesLaw.
Proof.
  pose proof FourTrails.answers as h. inversion h. repeat split;reflexivity.
Qed.

Theorem trails_law : TrailsLaw.
Proof.
  split;[intro c;destruct c;reflexivity|repeat split;reflexivity].
Qed.

Theorem fork_law : ForkLaw.
Proof.
  exact FourTrails.controls.
Qed.

Theorem withdraw_law : WithdrawLaw.
Proof.
  exact HeldRecords.no.
Qed.

Theorem confirm_law : ConfirmLaw.
Proof.
  exact HeldRecords.yes.
Qed.

Theorem open_law : OpenLaw.
Proof.
  exact HeldRecords.undecided.
Qed.

Theorem distance_law : DistanceLaw.
Proof.
  exact FewRecords.cheap.
Qed.

Theorem all_law : AllLaw.
Proof.
  exact FewRecords.full_price.
Qed.

Theorem disagree_law : DisagreeLaw.
Proof.
  exact FewRecords.split_answers.
Qed.

Theorem fresh_law : FreshLaw.
Proof.
  exact FourTrails.fresh_cost.
Qed.

Theorem copy_law : CopyLaw.
Proof.
  exact FourTrails.copy_cost.
Qed.

Theorem missing_law : MissingLaw.
Proof.
  exact FourTrails.missing_cost.
Qed.

Theorem receipt_law : ReceiptLaw.
Proof.
  exact FourTrails.receipt.
Qed.

Theorem clean_law : CleanLaw.
Proof.
  exact Finding.clean.
Qed.

Theorem diversion_law : DiversionLaw.
Proof.
  exact Finding.two.
Qed.

Theorem search_law : SearchLaw.
Proof.
  exact Finding.lower.
Qed.

Theorem scan_law : ScanLaw.
Proof.
  exact Finding.upper.
Qed.
