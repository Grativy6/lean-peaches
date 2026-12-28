From Stdlib Require Import List Arith ZArith Lia PeanoNat Bool.
Require PolynomialRows FitWord Cells20 RowCharge Witness20 Panels20 Stair20 OuterBits
    DeepPairs Twenty PermanentFit Nearest Trade20 ActualRows Feedback CarryReply Room105.
Open Scope nat_scope.
Definition Panel := Panels20.Panel.
Definition Agenda := Feedback.Agenda.
Definition allN (f:nat->Prop) := forall i,f i.
Definition allPanels (f:Panel->Prop) := forall l,f l.
Definition given (p q:Prop) := p->q.
Definition both (p q:Prop) := p /\ q.
Definition either (p q:Prop) := p \/ q.
Definition iffP (p q:Prop) := p<->q.
Definition eqN (i j:nat) := i=j.
Definition leN (i j:nat) := i<=j.
Definition before i j (x y:nat) := if i<?j then x else y.
Definition plus (i j:nat) := i+j.
Definition sub (i j:nat) := i-j.
Definition top (i j:nat) := Nat.max i j.
Definition modN (i j:nat) := i mod j.
Definition scale (i:nat) := 2^i.
Definition number (l:Panel) := length l.
Definition costA (a:Agenda) := length a.
Definition subset (p q:Panel) := incl p q.
Definition first := Panels20.first.
Definition middle := Panels20.middle.
Definition five := Panels20.five.
Definition qfive := Feedback.q5.
Definition qsix := Feedback.q6.
Definition finalStep := Feedback.wait.
Definition reads := ActualRows.reads.
Definition within := PermanentFit.within.
Definition paid := Cells20.counts.
Definition possible := ActualRows.cost.
Definition room := ActualRows.watched.
Definition feedback := Room105.adaptive.
Definition can := Room105.agenda.
Definition padding := Room105.padded.
Definition decides := ActualRows.decides.
Definition lasts := ActualRows.lasts.
Definition roster := ActualRows.roster.
Definition early := Room105.starts.
Definition sizes := NoDup Witness20.addresses /\ length Witness20.addresses=20 /\
  NoDup Room105.initial /\ length Room105.initial=24.
Definition deny (p:Prop) := ~p.

Definition ceiling : nat -> nat -> nat :=
  fun d L => before L 7 0 (top (plus L 1) (sub d 1))
.

Definition target : nat -> nat :=
  fun d => top 8 (sub d 1)
.

Definition price : nat -> nat :=
  fun d => before d 7 7 (before d 17 6 5)
.

Definition permitted : nat -> nat -> nat -> Prop :=
  fun d W b => both (leN 7 W) (either (leN 7 b)
    (either (both (leN 7 d) (leN 6 b)) (both (leN 17 d) (both (leN 15 W) (leN 5 b)))))
.

Definition StairLaw : Prop :=
  allN (fun d => given (leN 6 d) (allN (fun L => allN (fun B => allN (fun N =>
    iffP (decides d L B N) (leN B (ceiling d L)))))))
.

Definition OutcomeLaw : Prop :=
  allN (fun d => allN (fun x => allN (fun y => given (leN 6 d)
    (given (paid d x) (given (paid d y) (iffP (eqN (modN x 256) (modN y 256))
      (eqN (modN x (scale (target d))) (modN y (scale (target d))))))))))
.

Definition FirstLaw : Prop :=
  allN (fun N => allN (fun a => iffP (lasts 6 N a) (early a)))
.

Definition LaterLaw : Prop :=
  allN (fun d => allN (fun N => allN (fun a => given (leN 7 d)
    (iffP (lasts d N a) (roster a)))))
.

Definition CountsLaw : Prop :=
  sizes
.

Definition PaddedLaw : Prop :=
  allN (fun d => allN (fun N => allN (fun W => allN (fun n =>
    given (leN 6 d) (given (leN (plus 3 d) W) (given (paid d n) (padding d N W n)))))))
.

Definition FixedLaw : Prop :=
  allN (fun d => allN (fun N => allN (fun b => given (leN 6 d)
    (iffP (possible d N b) (leN (price d) b)))))
.

Definition ReachLaw : Prop :=
  allN (fun d => allN (fun N => allN (fun W => allN (fun b => given (leN 6 d)
    (iffP (room d N W b) (permitted d W b))))))
.

Definition SevenLaw : Prop :=
  allN (fun d => allN (fun N => given (leN 6 d) (reads d N first)))
.

Definition SixLaw : Prop :=
  allN (fun d => allN (fun N => given (leN 7 d) (reads d N middle)))
.

Definition FiveLaw : Prop :=
  allN (fun d => allN (fun N => given (leN 17 d) (reads d N five)))
.

Definition RequiredLaw : Prop :=
  allN (fun N => allPanels (fun l => iffP (reads 6 N l) (subset first l)))
.

Definition NearbyLaw : Prop :=
  allN (fun d => allN (fun N => allPanels (fun l => given (leN 7 d)
    (given (within l 7) (given (leN (number l) 6) (iffP (reads d N l) (subset middle l)))))))
.

Definition ClosestLaw : Prop :=
  allN (fun d => allN (fun N => allPanels (fun l => given (leN 17 d)
    (given (within l 15) (given (leN (number l) 5) (iffP (reads d N l) (subset five l)))))))
.

Definition AdaptiveLaw : Prop :=
  allN (fun d => allN (fun N => allN (fun b => given (leN 6 d)
    (iffP (feedback d N b) (leN 5 b)))))
.

Definition DirectedLaw : Prop :=
  both (eqN (costA qfive) 5)
    (allN (fun d => allN (fun N => given (leN 6 d) (can d N qfive))))
.

Definition ReplyLaw : Prop :=
  both (eqN (costA finalStep) 5)
    (allN (fun d => allN (fun N => given (leN 7 d) (can d N finalStep))))
.

Definition SplitLaw : Prop :=
  both (eqN (costA qsix) 6)
    (allN (fun d => allN (fun N => given (leN 6 d) (can d N qsix))))
.

Definition FortyLaw : Prop :=
  allN (fun N => both (reads 40 N five) (both (eqN (target 40) 39)
    (both (deny (decides 40 6 1 N)) (decides 40 7 39 N))))
.

Theorem stair_law : StairLaw.
Proof.
  intros d D L B N. pose proof (ActualRows.stairs d L B N D) as H.
  unfold Witness20.cap in H. unfold ceiling,before,plus,sub,top.
  rewrite Nat.add_1_r;exact H.
Qed.

Theorem outcome_law : OutcomeLaw.
Proof.
  intros d x y _. exact (ActualRows.outcome d x y).
Qed.

Theorem first_law : FirstLaw.
Proof.
  exact Room105.exactly6.
Qed.

Theorem later_law : LaterLaw.
Proof.
  exact ActualRows.exactly.
Qed.

Theorem counts_law : CountsLaw.
Proof.
  exact Room105.distinct.
Qed.

Theorem padded_law : PaddedLaw.
Proof.
  exact Room105.padding.
Qed.

Theorem fixed_law : FixedLaw.
Proof.
  exact ActualRows.prices.
Qed.

Theorem reach_law : ReachLaw.
Proof.
  exact ActualRows.bounds.
Qed.

Theorem seven_law : SevenLaw.
Proof.
  exact Room105.seven.
Qed.

Theorem six_law : SixLaw.
Proof.
  exact Room105.six.
Qed.

Theorem five_law : FiveLaw.
Proof.
  exact Room105.small.
Qed.

Theorem required_law : RequiredLaw.
Proof.
  exact Room105.essential.
Qed.

Theorem nearby_law : NearbyLaw.
Proof.
  exact Room105.six_rule.
Qed.

Theorem closest_law : ClosestLaw.
Proof.
  exact Room105.five_rule.
Qed.

Theorem adaptive_law : AdaptiveLaw.
Proof.
  exact Room105.feedback_price.
Qed.

Theorem directed_law : DirectedLaw.
Proof.
  split;[reflexivity|exact Room105.dynamic].
Qed.

Theorem reply_law : ReplyLaw.
Proof.
  split;[reflexivity|exact Room105.last].
Qed.

Theorem split_law : SplitLaw.
Proof.
  split;[reflexivity|exact Room105.split_round].
Qed.

(* Compare the requested width before any natural power reduction. *)
Local Opaque ActualRows.decides.
Theorem forty_law : FortyLaw.
Proof.
  intro N. refine (conj (Room105.small 40 N ltac:(lia)) (conj eq_refl (conj _ _))).
  - intro H. pose proof (proj1 (ActualRows.stairs 40 6 1 N ltac:(lia)) H) as L.
    change (1<=0) in L;lia.
  - unfold decides. rewrite ActualRows.stairs by lia. change (39<=39);lia.
Qed.
