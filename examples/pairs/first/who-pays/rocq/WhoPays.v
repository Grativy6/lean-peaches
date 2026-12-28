From Stdlib Require Import List Arith ZArith Lia Bool.
Require LastNode CellLaw DeepCells ModelsAndTests RivalCount FullAddresses PrefixPlan TwoRates.
Local Open Scope nat_scope.
Definition Nodes := list Z.
Definition Menu := Z->nat.
Definition allS (p:Nodes->Prop) := forall s,p s.
Definition someS (p:Nodes->Prop) := exists s,p s.
Definition allT (p:Menu->Prop) := forall t,p t.
Definition someT (p:Menu->Prop) := exists t,p t.
Definition allN (p:nat->Prop) := forall i,p i.
Definition given (p q:Prop) := p->q.
Definition both (p q:Prop) := p /\ q.
Definition iffP (p q:Prop) := p <-> q.
Definition eqN (x y:nat) := x=y.
Definition leN (x y:nat) := x<=y.
Definition ltN (x y:nat) := x<y.
Definition valid := FullAddresses.meter.
Definition canonical := FullAddresses.addresses.
Definition containsN (s:Nodes) (i:nat) := In (Z.of_nat i) s.
Definition demand (s:Nodes) (i:nat) := FullAddresses.rate s (Z.of_nat i).
Definition width (s:Nodes) (i:nat) := CellLaw.radius (Z.of_nat i) s.
Definition fixed (m:nat) : Menu := fun _=>m.
Definition atNode (menu:Menu) (i:nat) := menu (Z.of_nat i).
Definition accepted (s:Nodes) (t:Menu) (B:nat) := ModelsAndTests.supported 137 s t B.
Definition foil (s:Nodes) (t:Menu) (i:nat) :=
  exists f, ModelsAndTests.model 137 f /\ ModelsAndTests.reads 137 s t f /\
    forall n,(0<=n)%Z -> CellLaw.near (Z.of_nat i) n (width s i) -> ~LastNode.deep 13 (f n).
Definition spent (s:Nodes) (t:Menu) := DeepCells.sumOn t s.
Definition rowBitsN := FullAddresses.rows.
Definition statesN := FullAddresses.states.
Definition countAt := TwoRates.number.
Definition agrees := PrefixPlan.grouped.
Definition schedule := PrefixPlan.total.
Definition quote := PrefixPlan.charge.
Local Opaque FullAddresses.addresses FullAddresses.rate ModelsAndTests.supported.
Definition requestFor := FullAddresses.rate.

Definition fits : Nodes -> nat -> nat -> Prop :=
  fun s B m => someT (fun t => both (leN (spent s t) m) (accepted s t B))
.

Definition localFit : Nodes -> nat -> nat -> nat -> Prop :=
  fun s d B m => someT (fun t => both (agrees s d t)
    (both (leN (spent s t) m) (accepted s t B)))
.

Definition paid : Nodes -> Menu -> Prop :=
  fun s t => allN (fun i => given (containsN s i) (leN (demand s i) (atNode t i)))
.

Definition OriginalLaw : Prop :=
  allN (fun B => allN (fun m => given (leN 13 B) (
    iffP (someS (fun s => both (valid s) (fits s B m))) (leN 351 m))))
.

Definition RecordLaw : Prop :=
  valid canonical
.

Definition OtherLaw : Prop :=
  allS (fun s => given (valid s) (
    both (eqN (spent s (requestFor s)) 351) (both (eqN (rowBitsN s) 997) (eqN (statesN s) 2816))))
.

Definition ExactLaw : Prop :=
  allS (fun s => allT (fun t => allN (fun B =>
    given (valid s) (given (leN 13 B) (
    iffP (accepted s t B) (paid s t))))))
.

Definition RivalLaw : Prop :=
  allS (fun s => allT (fun t => allN (fun i =>
    given (valid s) (given (containsN s i) (given (ltN (atNode t i) (demand s i)) (
    foil s t i))))))
.

Definition FlatLaw : Prop :=
  allN (fun B => allN (fun m => given (leN 13 B) (
    iffP (accepted canonical (fixed m) B) (leN 13 m))))
.

Definition CountsLaw : Prop :=
  allS (fun s => given (valid s) (
    both (eqN (countAt s 0) 32) (eqN (countAt s 13) 2)))
.

Definition TwinsLaw : Prop :=
  both (containsN canonical 98) (both (containsN canonical 2146)
    (both (eqN (demand canonical 98) 13) (both (eqN (demand canonical 2146) 13)
    (both (eqN (width canonical 98) 12) (eqN (width canonical 2146) 12)))))
.

Definition CurrentLaw : Prop :=
  allS (fun s => allN (fun d => allN (fun B =>
    allN (fun m => given (valid s) (given (leN 13 B) (
    iffP (localFit s d B m) (leN (quote s d) m)))))))
.

Definition SameLaw : Prop :=
  allS (fun s => allN (fun d => given (valid s) (
    eqN (quote s d) (quote canonical d))))
.

Definition TotalsLaw : Prop :=
  allS (fun s => allN (fun d => given (valid s) (
    eqN (quote s d) (schedule d))))
.

Definition AnyCutLaw : Prop :=
  allN (fun d => allN (fun B => allN (fun m =>
    given (leN 13 B) (
    iffP (someS (fun s => both (valid s) (localFit s d B m))) (leN (schedule d) m)))))
.

Definition SixLaw : Prop :=
  allS (fun s => given (valid s) (
    eqN (quote s 6) 389))
.

Definition SevenLaw : Prop :=
  allN (fun d => allN (fun B => given (leN 13 B) (
    iffP (someS (fun s => both (valid s) (localFit s d B 351))) (leN 7 d))))
.

Theorem original_law : OriginalLaw.
Proof.
  exact FullAddresses.any_list_351.
Qed.

Theorem record_law : RecordLaw.
Proof.
  exact FullAddresses.complete.
Qed.

Theorem other_law : OtherLaw.
Proof.
  exact FullAddresses.any_numbers.
Qed.

Theorem exact_law : ExactLaw.
Proof.
  intros s t B h late. split.
  - intros ok i mem. exact (proj1 (FullAddresses.exact _ _ _ h late) ok _ mem).
  - intro rule;apply (proj2 (FullAddresses.exact _ _ _ h late)).
    intros j mem. pose proof (proj1 (proj2 (proj2 (proj2 (proj1 h)))) j mem) as pos.
    specialize (rule (Z.to_nat j)). unfold containsN,demand,atNode in rule.
    rewrite Z2Nat.id in rule by lia. exact (rule mem).
Qed.

Theorem rival_law : RivalLaw.
Proof.
  intros s t i h mem gap. exact (FullAddresses.fail_one s t _ h mem gap).
Qed.

Theorem flat_law : FlatLaw.
Proof.
  intros B m h. exact (TwoRates.flat m B h).
Qed.

Theorem counts_law : CountsLaw.
Proof.
  intros s h. unfold both,eqN,countAt. rewrite (TwoRates.frequency 0 _ h),(TwoRates.frequency 13 _ h).
  exact TwoRates.census.
Qed.

Theorem twins_law : TwinsLaw.
Proof.
  exact TwoRates.twins.
Qed.

Theorem current_law : CurrentLaw.
Proof.
  intros s d B m h late. exact (PrefixPlan.optimum s d m B h late).
Qed.

Theorem same_law : SameLaw.
Proof.
  exact PrefixPlan.same_charge.
Qed.

Theorem totals_law : TotalsLaw.
Proof.
  exact PrefixPlan.price.
Qed.

Theorem any_cut_law : AnyCutLaw.
Proof.
  intros d B m h. exact (PrefixPlan.all_lists d m B h).
Qed.

Theorem six_law : SixLaw.
Proof.
  intros s h. exact (PrefixPlan.price s 6 h).
Qed.

Theorem seven_law : SevenLaw.
Proof.
  intros d B h. exact (iff_trans (PrefixPlan.all_lists d 351 B h) (TwoRates.at_seven d)).
Qed.
