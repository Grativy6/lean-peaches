From Stdlib Require Import Arith PeanoNat Bool List Lia ZArith.
Require OrbitCounts SignalTable ExchangeRule Hint Lost Repeater ShortClock TwoWires Dyadic MoreLimits.
Open Scope nat_scope.

Definition Hint := Hint.Hint.
Definition Info := ExchangeRule.Info.
Definition Logic := TwoWires.Logic.
Definition Code := ExchangeRule.Code.
Definition Tag := Hint.Tag.
Definition allN (f:nat->Prop) := forall i,f i.
Definition allHints (f:Hint->Prop) := forall h,f h.
Definition allLogic (f:Logic->Prop) := forall g,f g.
Definition allInfo (f:Info->Prop) := forall u,f u.
Definition allCodes (f:Code->Prop) := forall c,f c.
Definition someN (f:nat->Prop) := exists i,f i.
Definition someTag (f:Tag->Prop) := exists g,f g.
Definition both (p q:Prop) := p /\ q.
Definition either (p q:Prop) := p \/ q.
Definition deny (p:Prop) := ~p.
Definition given (p q:Prop) := p->q.
Definition iffP (p q:Prop) := p<->q.
Definition eqN (a b:nat) := a=b.
Definition eqB (a b:bool) := a=b.
Definition leN (a b:nat) := a<=b.
Definition ltN (a b:nat) := a<b.
Definition addN := Nat.add.
Definition scale (a:nat) := 2^a.
Definition count := OrbitCounts.seen.
Definition answers := ExchangeRule.answers.
Definition protects := ExchangeRule.protects.
Definition shared := Hint.shared.
Definition known := ExchangeRule.known.
Definition hidden := ExchangeRule.hidden.
Definition tagBy := Hint.use.
Definition bounded := Hint.bounded.
Definition repeated := Hint.repeats.
Definition raw := TwoWires.raw.
Definition gate := TwoWires.pick.
Definition parity := TwoWires.unique.
Definition commonRule := TwoWires.same.
Definition special := TwoWires.guide.
Definition enlarged := MoreLimits.expanded.
Definition price := MoreLimits.price.
Definition cycle := MoreLimits.cycle.
Definition plan := MoreLimits.design.
Definition hint := MoreLimits.group.
Definition dial := MoreLimits.dial.

Definition apart : Hint -> nat -> nat -> Prop :=
  fun h i j => deny (eqB (h i) (h j))
.

Definition input : Hint -> Prop :=
  fun h => either (apart h 11 46) (both (apart h 11 14) (apart h 11 29))
.

Definition plain : Hint -> Prop :=
  fun h => both (apart h 11 14) (both (apart h 27 29) (apart h 91 123))
.

Definition stable : Hint -> Prop :=
  fun h => both (plain h) (apart h 14 46)
.

Definition cheap : Hint -> Prop :=
  fun h => both (stable h) (apart h 14 91)
.

Definition may : Info -> Hint -> nat -> Prop :=
  fun u h m => someTag (fun f => both (bounded m f) (answers u (tagBy h f)))
.

Definition periodic : Info -> Hint -> nat -> nat -> Prop :=
  fun u h m p => someTag (fun f => both (bounded m f) (both (answers u (tagBy h f)) (repeated p f)))
.

Definition cycling : Hint -> nat -> Prop :=
  fun h m => someN (fun p => both (ltN 0 p) (periodic hidden h m p))
.

Definition EdgesLaw : Prop :=
  allInfo (fun u => allCodes (fun f => iffP (answers u f) (protects u f)))
.

Definition OriginalLaw : Prop :=
  allN (fun m => iffP (shared m) (leN 3 m))
.

Definition BitsLaw : Prop :=
  allN (fun b => iffP (shared (scale b)) (leN 2 b))
.

Definition KnownLaw : Prop :=
  allHints (fun h => allN (fun m => iffP (may known h m)
    (either (both (leN 2 m) (input h)) (leN 3 m))))
.

Definition LostLaw : Prop :=
  allHints (fun h => allN (fun m => iffP (may hidden h m) (both (plain h) (leN 3 m))))
.

Definition ForeverLaw : Prop :=
  allN (fun b => given (leN 12 b) (both (eqN (count 14 b) (count 46 1))
    (deny (eqN (count 14 (addN b 1)) (count 46 (addN 1 1))))))
.

Definition CycleLaw : Prop :=
  allHints (fun h => allN (fun m => iffP (cycling h m)
    (either (both (cheap h) (leN 3 m)) (both (stable h) (leN 4 m)))))
.

Definition EightLaw : Prop :=
  allHints (fun h => given (cheap h) (periodic hidden h 3 8))
.

Definition ShortestLaw : Prop :=
  allHints (fun h => allN (fun p => given (periodic hidden h 3 p)
    (given (ltN 0 p) (leN 8 p))))
.

Definition OneLaw : Prop :=
  allHints (fun h => iffP (both (may known h 2) (cycling h 3)) (commonRule h))
.

Definition GuideLaw : Prop :=
  both (may known special 2) (periodic hidden special 3 8)
.

Definition SingleLaw : Prop :=
  allN (fun i => iffP (may known (raw i) 2)
    (either (eqN i 0) (either (eqN i 2) (eqN i 5))))
.

Definition ImpossibleLaw : Prop :=
  allN (fun i => allN (fun m => deny (may hidden (raw i) m)))
.

Definition TwoLaw : Prop :=
  allLogic (fun g => allN (fun i => allN (fun j => given (leN i j)
    (iffP (someN (fun m => cycling (gate g i j) m))
      (both (eqN i 2) (both (eqN j 5) (parity g)))))))
.

Definition UniformLaw : Prop :=
  allN (fun a => allN (fun b => eqN (count (scale a) b) (scale a)))
.

Definition EnlargedLaw : Prop :=
  allN (fun m => iffP (enlarged m) (leN 3 m))
.

Definition PriceLaw : Prop :=
  allN (fun a => allN (fun m => iffP (price a m) (both (leN 3 a) (leN 3 m))))
.

Definition WitnessLaw : Prop :=
  both (plan 3 3 hint dial)
    (allN (fun c => allN (fun b => eqN (dial c (addN b 8)) (dial c b))))
.

Definition LimitLaw : Prop :=
  allN (fun p => given (cycle 3 3 p) (given (ltN 0 p) (leN 8 p)))
.

Theorem edges_law : EdgesLaw.
Proof.
  exact ExchangeRule.criterion.
Qed.

Theorem original_law : OriginalLaw.
Proof.
  exact Hint.width.
Qed.

Theorem bits_law : BitsLaw.
Proof.
  intro b. unfold shared,scale,iffP,leN. rewrite Hint.width.
  split.
  - destruct b as [|[|b]];cbn;lia.
  - intro H. pose proof (Nat.pow_le_mono_r 2 2 b ltac:(lia) H) as P.
    change (4<=2^b) in P;lia.
Qed.

Theorem known_law : KnownLaw.
Proof.
  exact Hint.known_exact.
Qed.

Theorem lost_law : LostLaw.
Proof.
  exact Lost.hidden_exact.
Qed.

Theorem forever_law : ForeverLaw.
Proof.
  exact SignalTable.tail.
Qed.

Theorem cycle_law : CycleLaw.
Proof.
  exact Repeater.period_price.
Qed.

Theorem eight_law : EightLaw.
Proof.
  exact Repeater.short.
Qed.

Theorem shortest_law : ShortestLaw.
Proof.
  exact ShortClock.least.
Qed.

Theorem one_law : OneLaw.
Proof.
  exact TwoWires.both_uses.
Qed.

Theorem guide_law : GuideLaw.
Proof.
  destruct (proj2 (TwoWires.common _) TwoWires.exact_hint) as [A C].
  split;[apply Hint.useful|apply Repeater.short];easy.
Qed.

Theorem single_law : SingleLaw.
Proof.
  exact TwoWires.raw_known.
Qed.

Theorem impossible_law : ImpossibleLaw.
Proof.
  exact TwoWires.raw_hidden.
Qed.

Theorem two_law : TwoLaw.
Proof.
  exact TwoWires.pair_rule.
Qed.

Theorem uniform_law : UniformLaw.
Proof.
  exact Dyadic.uniform.
Qed.

Theorem enlarged_law : EnlargedLaw.
Proof.
  exact MoreLimits.expanded_iff.
Qed.

Theorem price_law : PriceLaw.
Proof.
  exact MoreLimits.bill.
Qed.

Theorem witness_law : WitnessLaw.
Proof.
  split;[exact MoreLimits.reach|exact MoreLimits.repeat8].
Qed.

Theorem limit_law : LimitLaw.
Proof.
  exact MoreLimits.minimum.
Qed.
