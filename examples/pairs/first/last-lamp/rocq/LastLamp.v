From Stdlib Require Import List Arith Lia Bool PeanoNat.
Require VoteOverlap Paths Middle LampDesk OneWire AllLit Panels Follow PriceFour Combined Examples.

Definition Plan := LampDesk.Plan.
Definition allN (f:nat->Prop) := forall i, f i.
Definition allPlans (f:Plan->Prop) := forall p, f p.
Definition both (p q:Prop) := p /\ q.
Definition either (p q:Prop) := p \/ q.
Definition deny (p:Prop) := ~ p.
Definition given (p q:Prop) := p -> q.
Definition iffP (p q:Prop) := p <-> q.
Definition eqN (a b:nat) := a=b.
Definition leN (a b:nat) := a<=b.
Definition ltN (a b:nat) := a<b.
Definition plus (a b:nat) := a+b.
Definition sub (a b:nat) := a-b.
Definition half (a:nat) := a/2.
Definition scale (a:nat) := 2^a.
Definition select := VoteOverlap.binom.
Definition total := Paths.run.
Definition zeroCase (m a b:nat) := if m=?0 then a else b.
Definition fixed := Panels.fixed.
Definition adaptive := Follow.adaptive.
Definition matchesAll := LampDesk.correct.
Definition separates := LampDesk.safe.
Definition same (p:Plan) i j := LampDesk.first p i=LampDesk.first p j.
Definition strategy := LampDesk.valid.
Definition menu := LampDesk.allows.
Definition seats := Middle.seats.
Definition makePlan := LampDesk.survey.
Definition single := OneWire.wire.
Definition visible := PriceFour.room.
Definition joint := Combined.together.

Definition bottom : nat -> nat -> nat :=
  fun d q => half (sub (plus d 1) q)
.

Definition middle : nat -> nat -> nat :=
  fun d q => total (plus q 1) (fun i => select d (plus (bottom d q) i))
.

Definition peak : nat -> nat :=
  fun m => zeroCase m 0 (select m (half m))
.

Definition FixedLaw : Prop :=
  allN (fun n => allN (fun m => iffP (fixed n m) (leN n (peak m))))
.

Definition AdaptiveLaw : Prop :=
  allN (fun n => allN (fun d => iffP (adaptive n d) (leN n (scale d))))
.

Definition LinkLaw : Prop :=
  allN (fun n => allN (fun d => iffP (menu n d 1) (fixed n (plus d 1))))
.

Definition ReceiptLaw : Prop :=
  allN (fun n => allPlans (fun p => iffP (matchesAll n p) (separates n p)))
.

Definition IdentityLaw : Prop :=
  allN (fun n => allPlans (fun p => given (matchesAll n p)
    (allN (fun i => allN (fun j => given (ltN i n) (given (ltN j n)
      (given (same p i j) (eqN i j))))))))
.

Definition MenuLaw : Prop :=
  allN (fun n => allN (fun d => allN (fun q => given (ltN 0 q)
    (iffP (menu n d q) (leN n (seats d q))))))
.

Definition RuleLaw : Prop :=
  allN (fun d => allN (fun q => eqN (seats d q) (middle d q)))
.

Definition ConstructionLaw : Prop :=
  allN (fun n => allN (fun d => allN (fun q => given (ltN 0 q)
    (given (leN n (seats d q)) (strategy n d q (makePlan d q))))))
.

Definition FullLaw : Prop :=
  allN (fun d => allN (fun q => given (ltN 0 q)
    (iffP (menu (scale d) d q) (leN d q))))
.

Definition WireLaw : Prop :=
  allN (fun n => allN (fun k => iffP (single n k) (menu n (plus k 1) 1)))
.

Definition FourLaw : Prop :=
  allN (fun n => iffP (visible n 2) (leN n 41))
.

Definition FiveLaw : Prop :=
  allN (fun n => iffP (visible n 1) (leN n 42))
.

Definition TogetherLaw : Prop :=
  allN (fun n => iffP (joint n 1 2) (leN n 41))
.

Definition FrontierLaw : Prop :=
  allN (fun h => allN (fun q => iffP (joint 42 h q)
    (either (both (eqN h 0) (leN 2 q)) (both (eqN h 1) (leN 3 q)))))
.

Definition OriginalLaw : Prop :=
  both (both (both (fixed 17 6) (deny (fixed 17 5)))
      (both (adaptive 17 5) (deny (adaptive 17 4))))
    (both (both (fixed 42 8) (deny (fixed 42 7)))
      (both (adaptive 42 6) (deny (adaptive 42 5))))
.

Definition PricesLaw : Prop :=
  both (eqN (seats 6 1) 35) (both (eqN (seats 6 2) 50)
    (both (eqN (seats 6 3) 56) (both (eqN (seats 6 4) 62)
      (both (eqN (seats 6 5) 63) (eqN (seats 6 6) 64)))))
.

Theorem fixed_law : FixedLaw.
Proof.
  exact Panels.fixed_iff.
Qed.

Theorem adaptive_law : AdaptiveLaw.
Proof.
  exact Follow.adaptive_iff.
Qed.

Theorem link_law : LinkLaw.
Proof.
  intros n d. unfold plus. rewrite Nat.add_1_r. symmetry. apply Panels.from_menu.
Qed.

Theorem receipt_law : ReceiptLaw.
Proof.
  intros n p. split;[apply LampDesk.necessary|apply LampDesk.sufficient].
Qed.

Theorem identity_law : IdentityLaw.
Proof.
  intros n p C i j I J. exact (LampDesk.injective n p (LampDesk.necessary n p C) i j I J).
Qed.

Theorem menu_law : MenuLaw.
Proof.
  exact LampDesk.capacity.
Qed.

Theorem rule_law : RuleLaw.
Proof.
  intros d q. unfold middle,plus. rewrite Nat.add_1_r. exact (Middle.price d q).
Qed.

Theorem construction_law : ConstructionLaw.
Proof.
  exact LampDesk.build.
Qed.

Theorem full_law : FullLaw.
Proof.
  exact AllLit.full_iff.
Qed.

Theorem wire_law : WireLaw.
Proof.
  intros n k. unfold plus. rewrite Nat.add_1_r. apply OneWire.nothing_saved.
Qed.

Theorem four_law : FourLaw.
Proof.
  exact Examples.exact4.
Qed.

Theorem five_law : FiveLaw.
Proof.
  exact Examples.exact5.
Qed.

Theorem together_law : TogetherLaw.
Proof.
  exact Examples.joint.
Qed.

Theorem frontier_law : FrontierLaw.
Proof.
  exact Examples.frontier.
Qed.

Theorem original_law : OriginalLaw.
Proof.
  unfold OriginalLaw,both,deny,fixed,adaptive.
  rewrite !Panels.fixed_iff,!Follow.adaptive_iff. vm_compute. lia.
Qed.

Theorem prices_law : PricesLaw.
Proof.
  unfold PricesLaw,both,seats,eqN. rewrite !Middle.price. vm_compute. tauto.
Qed.
