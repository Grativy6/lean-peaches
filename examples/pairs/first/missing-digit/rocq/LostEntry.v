From Stdlib Require Import List Arith Bool.
Require CutMenus Score10 Twenty10 Prize10 Advice10 Fees10 Partition10 Hints10 Gap10 Cuts10 Display10.
Definition Row := CutMenus.Row.
Definition A := CutMenus.A.
Definition B := CutMenus.B.
Definition C := CutMenus.C.
Definition allN (p:nat->Prop) := forall n,p n.
Definition allW (p:(nat->nat)->Prop) := forall w,p w.
Definition allH (p:Advice10.Hint->Prop) := forall h,p h.
Definition allR (p:Row->Prop) := forall i,p i.
Definition given (p q:Prop) := p->q.
Definition both (p q:Prop) := p /\ q.
Definition deny (p:Prop) := ~p.
Definition iffP (p q:Prop) := p<->q.
Definition eqN (i j:nat) := i=j.
Definition leN (i j:nat) := i<=j.
Definition ltN (i j:nat) := i<j.
Definition eqR (i j:Row) := i=j.
Definition isN (i j:nat) := Nat.eqb i j.
Definition andB := andb.
Definition orB := orb.
Definition pick (b:bool) (x y:nat) := if b then x else y.
Definition modN (i j:nat) := i mod j.
Definition power (k:nat) := 2^k.
Definition trit := Twenty10.trit.
Definition ink := Twenty10.ink.
Definition Tape := list nat.
Definition empty : list nat := nil.
Definition addD (x:nat) (xs:list nat) := cons x xs.
Definition displays w xs := Display10.table w=xs.
Definition clean := Display10.clean.
Definition after := Score10.after.
Definition present := Score10.present.
Definition distinct := Score10.distinct.
Definition safe := Score10.safe.
Definition price := Twenty10.price.
Definition plan := Advice10.plan.
Definition budget := Advice10.budget.
Definition silent := Advice10.silent.
Definition fixed := Advice10.fixed.
Definition flag := Advice10.flag.
Definition informed := Advice10.informed.
Definition reveal := Advice10.reveal.
Definition precise := Advice10.precise.
Definition bestBit := Partition10.bestBit.
Definition adjacentMaker := Partition10.adjacentMaker.
Definition lonely := Partition10.except.
Definition isolated := Partition10.isolated.
Definition binary := Hints10.binary.
Definition phase := Score10.phase.
Definition collisionAt := Cuts10.collisionAt.

Definition standard : Tape :=
  addD 0 (addD 0 (addD 1 (addD 1 (addD 7 (addD 7 (addD 3 (addD 3 (addD 9 (addD 9 empty)))))))))
.

Definition pairA : Tape :=
  addD 0 (addD 0 (addD 1 (addD 1 (addD 3 (addD 3 (addD 0 (addD 1 (addD 10 (addD 10 empty)))))))))
.

Definition pairB : Tape :=
  addD 0 (addD 0 (addD 10 (addD 10 (addD 0 (addD 1 (addD 3 (addD 3 (addD 1 (addD 1 empty)))))))))
.

Definition tariff : nat -> nat -> nat -> nat -> nat :=
  fun a b c d =>
    pick (andB (andB (isN a b) (isN b c)) (isN c d)) 20
      (pick (andB (isN a c) (isN b d)) 15
        (pick (orB (andB (isN a b) (isN c d)) (andB (isN a d) (isN b c))) 12 19))
.

Definition stopAt : nat -> nat :=
  fun m => pick (isN (modN m 10) 2) 4 2
.

Definition OriginalLaw : Prop :=
  allN (fun k => given (leN 1 k) (allR (fun i => allR (fun j =>
    given (eqN (trit (power k) i) (trit (power k) j)) (eqR i j)))))
.

Definition FloorLaw : Prop :=
  allN (fun q => allW (fun w => allN (fun m =>
    given (ltN 0 q) (given (clean q w m) (leN 3 q)))))
.

Definition PhotoLaw : Prop :=
  both (eqN (trit 16 A) 1) (both (eqN (trit 16 B) 2) (eqN (trit 16 C) 0))
.

Definition DamageLaw : Prop :=
  both (present 16 A 0) (both (present 16 B 1) (both (present 16 C 3)
    (both (eqN (modN (after ink 16 A 0) 3) 1) (both (eqN (modN (after ink 16 B 1) 3) 1)
      (eqN (modN (after ink 16 C 3) 3) 1)))))
.

Definition FailureLaw : Prop :=
  deny (distinct 3 ink)
.

Definition ReductionLaw : Prop :=
  allN (fun q => allW (fun w => iffP (distinct q w) (safe q w)))
.

Definition WorksLaw : Prop :=
  distinct 20 price
.

Definition MinimalLaw : Prop :=
  allN (fun q => given (ltN 0 q) (allW (fun w => given (distinct q w) (leN 20 q))))
.

Definition ExamplesLaw : Prop :=
  both (displays price standard) (both (displays (adjacentMaker 1) pairA)
    (displays (adjacentMaker 0) pairB))
.

Definition CompleteLaw : Prop :=
  allN (fun k => given (leN 1 k) (clean 20 price (power k)))
.

Definition OptionalLaw : Prop :=
  plan 20 silent fixed
.

Definition OppositeLaw : Prop :=
  plan 15 flag informed
.

Definition AdjacentLaw : Prop :=
  plan 12 bestBit adjacentMaker
.

Definition SeparateLaw : Prop :=
  plan 19 lonely isolated
.

Definition FullLaw : Prop :=
  plan 12 reveal precise
.

Definition BlindPriceLaw : Prop :=
  allN (fun u => iffP (budget silent u) (leN 20 u))
.

Definition PairPriceLaw : Prop :=
  allN (fun u => iffP (budget flag u) (leN 15 u))
.

Definition BestPriceLaw : Prop :=
  allN (fun u => iffP (budget bestBit u) (leN 12 u))
.

Definition AlonePriceLaw : Prop :=
  allN (fun u => iffP (budget lonely u) (leN 19 u))
.

Definition FullPriceLaw : Prop :=
  allN (fun u => iffP (budget reveal u) (leN 12 u))
.

Definition AllHintsLaw : Prop :=
  allH (fun t => given (binary t) (allN (fun u =>
    iffP (budget t u) (leN (tariff (t 2) (t 4) (t 8) (t 6)) u))))
.

Definition CutLaw : Prop :=
  allN (fun m => given (leN 2 m) (given (phase (modN m 10)) (allN (fun b =>
    iffP (collisionAt m b) (leN (stopAt m) b)))))
.

Definition SixLaw : Prop :=
  both (deny (collisionAt 16 1)) (collisionAt 16 2)
.

Definition SevenLaw : Prop :=
  both (deny (collisionAt 32 3)) (collisionAt 32 4)
.

Theorem original_law : OriginalLaw.
Proof.
  exact Twenty10.one_trit.
Qed.

Theorem floor_law : FloorLaw.
Proof.
  exact Display10.clean_floor.
Qed.

Theorem photo_law : PhotoLaw.
Proof.
  exact Twenty10.photo.
Qed.

Theorem damage_law : DamageLaw.
Proof.
  exact Twenty10.collision.
Qed.

Theorem failure_law : FailureLaw.
Proof.
  exact Twenty10.old_fails.
Qed.

Theorem reduction_law : ReductionLaw.
Proof.
  exact Score10.reduction.
Qed.

Theorem works_law : WorksLaw.
Proof.
  exact Twenty10.works.
Qed.

Theorem minimal_law : MinimalLaw.
Proof.
  exact Prize10.minimal.
Qed.

Theorem examples_law : ExamplesLaw.
Proof.
  exact Display10.examples.
Qed.

Theorem complete_law : CompleteLaw.
Proof.
  exact Twenty10.complete.
Qed.

Theorem optional_law : OptionalLaw.
Proof.
  exact Advice10.no_hint.
Qed.

Theorem opposite_law : OppositeLaw.
Proof.
  exact Advice10.one_hint.
Qed.

Theorem adjacent_law : AdjacentLaw.
Proof.
  exact Partition10.two.
Qed.

Theorem separate_law : SeparateLaw.
Proof.
  exact Partition10.one.
Qed.

Theorem full_law : FullLaw.
Proof.
  exact Advice10.full_hint.
Qed.

Theorem blind_price_law : BlindPriceLaw.
Proof.
  exact Advice10.triple_price.
Qed.

Theorem pair_price_law : PairPriceLaw.
Proof.
  exact Fees10.pair_price.
Qed.

Theorem best_price_law : BestPriceLaw.
Proof.
  exact Hints10.adjacent.
Qed.

Theorem alone_price_law : AlonePriceLaw.
Proof.
  exact Hints10.one_out.
Qed.

Theorem full_price_law : FullPriceLaw.
Proof.
  exact Fees10.full_price.
Qed.

Theorem all_hints_law : AllHintsLaw.
Proof.
  exact Hints10.all_bits.
Qed.

Theorem cut_law : CutLaw.
Proof.
  exact Gap10.cuts.
Qed.

Theorem six_law : SixLaw.
Proof.
  pose proof (Gap10.cuts 16 ltac:(repeat constructor) (or_intror (or_intror (or_intror eq_refl)))) as h.
  split;[intro e;exact (Nat.nle_succ_diag_l 1 (proj1 (h 1) e))|exact (proj2 (h 2) (le_n _))].
Qed.

Theorem seven_law : SevenLaw.
Proof.
  pose proof (Gap10.cuts 32 ltac:(repeat constructor) (or_introl eq_refl)) as h.
  split;[intro e;exact (Nat.nle_succ_diag_l 3 (proj1 (h 3) e))|exact (proj2 (h 4) (le_n _))].
Qed.
