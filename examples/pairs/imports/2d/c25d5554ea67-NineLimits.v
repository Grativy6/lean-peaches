From Stdlib Require Import ZArith Arith Lia.
Require OddArithmetic RowScale ShortPrice SevenLamps SmallRows QuadraticRows
  PolynomialRows HeightSteps ThreePrices.
Open Scope nat_scope.

Definition allN (p:nat->Prop) := forall n,p n.
Definition both (p q:Prop) := p /\ q.
Definition either (p q:Prop) := p \/ q.
Definition given (p q:Prop) := p -> q.
Definition iffP (p q:Prop) := p <-> q.
Definition deny (p:Prop) := ~p.
Definition eqN (x y:nat) := x=y.
Definition leN (x y:nat) := x<=y.
Definition widthCost := SevenLamps.widthCost.
Definition full := RowScale.hit.
Definition oneRow n := exists b,2<=b /\ n+1=OddArithmetic.power b.
Definition expected (n k:nat) :=
  match k with
  | 0 => 0<n
  | 1 => oneRow n
  | 2 => n=5 \/ n=90
  | 3 => n=7 \/ n=23
  | _ => n=2*k+1
  end.
Definition later := HeightSteps.later.
Definition zeros := HeightSteps.zeros.
Definition reaches k c n := (PolynomialRows.bits c<=HeightSteps.total k n)%Z.
Definition base (k:nat) := 2*k.
Definition high k c n := later k n /\ exists b,c<=b /\ RowScale.ways n k=OddArithmetic.power b.
Definition thirdSame t m := snd (SmallRows.seq (t+3*m))=snd (SmallRows.seq t).
Definition thirdDepth t m d := (QuadraticRows.seven d|QuadraticRows.delta t m)%Z.
Definition jumpDepth m d := (QuadraticRows.seven d|Z.of_nat m)%Z.
Definition n7941 := Z.to_nat 7941%Z.
Definition n11939 := Z.to_nat 11939%Z.

Definition gate : nat -> nat -> nat -> Prop :=
  fun k c d => allN (fun n => given (later k n) (given (zeros k d n) (reaches k c n)))
.

Definition firstAt : nat -> nat -> nat -> Prop :=
  fun k d b => both (later k b) (both (zeros k d b)
    (allN (fun n => given (later k n) (given (zeros k d n) (leN b n)))))
.

Definition cheap : nat -> nat -> nat -> nat -> Prop :=
  fun k c d b => both (later k b) (both (zeros k d b) (deny (reaches k c b)))
.

Definition tailCase : nat -> nat -> Prop :=
  fun n k => either (both (eqN k 4) (high k 26 n))
    (either (both (eqN k 6) (high k 72 n)) (both (eqN k 8) (high k 101 n)))
.

Definition PowerLaw : Prop :=
  allN (fun n => allN (fun k => iffP (widthCost n k) (full n k)))
.

Definition BoundaryLaw : Prop :=
  allN (fun n => both (iffP (widthCost n 0) (leN 1 n)) (iffP (widthCost n 1) (oneRow n)))
.

Definition ExceptionalLaw : Prop :=
  allN (fun n => both
    (iffP (widthCost n 2) (either (eqN n 5) (eqN n 90)))
    (iffP (widthCost n 3) (either (eqN n 7) (eqN n 23))))
.

Definition OddLaw : Prop :=
  allN (fun n => both (iffP (widthCost n 5) (eqN n 11))
    (both (iffP (widthCost n 7) (eqN n 15)) (iffP (widthCost n 9) (eqN n 19))))
.

Definition SpacingLaw : Prop :=
  allN (fun t => allN (fun m => allN (fun d =>
    iffP (thirdDepth t m d) (jumpDepth m d))))
.

Definition ReturnLaw : Prop :=
  allN (fun t => allN (fun m => iffP (thirdSame t m) (eqN m 0)))
.

Definition FirstLaw : Prop :=
  both (firstAt 4 8 483) (both (firstAt 6 12 1829) (firstAt 8 16 n7941))
.

Definition PriceLaw : Prop :=
  allN (fun d => both (iffP (gate 4 26 d) (leN 8 d))
    (both (iffP (gate 6 72 d) (leN 19 d)) (iffP (gate 8 101 d) (leN 18 d))))
.

Definition CheapLaw : Prop :=
  both (cheap 4 26 7 82) (both (cheap 6 72 18 n11939) (cheap 8 101 17 n7941))
.

Definition RelayLaw : Prop :=
  allN (fun k => allN (fun d => allN (fun c => given (leN 1 k)
    (given (gate k d (base k)) (given (gate k c d)
      (allN (fun n => given (later k n) (given (widthCost n k) (reaches k c n)))))))))
.

Definition StartLaw : Prop :=
  both (gate 6 19 12) (gate 8 18 16)
.

Definition MapLaw : Prop :=
  allN (fun n => allN (fun k => given (leN k 9)
    (iffP (widthCost n k) (either (expected n k) (tailCase n k)))))
.

Definition ObstructionLaw : Prop :=
  allN (fun n => allN (fun k => given (leN k 9)
    (iffP (iffP (widthCost n k) (expected n k)) (deny (tailCase n k)))))
.

Theorem power_law : PowerLaw.
Proof. exact SevenLamps.power_law. Qed.

Theorem boundary_law : BoundaryLaw.
Proof.
  intro n. unfold iffP,widthCost,oneRow,both,leN.
  rewrite (SevenLamps.power_law n 0),(SevenLamps.power_law n 1).
  unfold SevenLamps.full,RowScale.hit. split.
  - split;[intros [E _];lia|intro E;split;[lia|exists 0;reflexivity]].
  - assert (C : RowScale.ways n 1=n+1).
    { destruct n;[reflexivity|]. pose proof (RowScale.middle n). lia. }
    rewrite C. split.
    + intros [L [b E]]. exists b. split;[|exact E]. destruct b as [|[|b]];try lia.
      * change (n+1=1) in E. lia.
      * change (n+1=2) in E. lia.
    + intros [b [D E]]. pose proof (OddArithmetic.mono 2 b D) as C2.
      change (4<=OddArithmetic.power b) in C2. split;[lia|now exists b].
Qed.

Theorem exceptional_law : ExceptionalLaw.
Proof. intro n;split;[exact (QuadraticRows.two_iff n)|exact (QuadraticRows.three_iff n)]. Qed.

Theorem odd_law : OddLaw.
Proof. exact SevenLamps.odd_law. Qed.

Theorem spacing_law : SpacingLaw.
Proof. exact QuadraticRows.same_depth. Qed.

Theorem return_law : ReturnLaw.
Proof.
  intros t m. split.
  - intro E. destruct m;[reflexivity|exfalso;exact (QuadraticRows.no_repeat t (S m) ltac:(lia) E)].
  - intros ->. unfold thirdSame. now rewrite Nat.add_0_r.
Qed.

Lemma from_floor k d b :
    later k b -> HeightSteps.floor_row k d (Z.of_nat b) ->
    (HeightSteps.sample k (Z.of_nat b) mod PolynomialRows.bits d=0)%Z ->
    firstAt k d b.
Proof.
  intros L H V. split;[assumption|split].
  - pose proof (HeightSteps.read k (Z.of_nat b) (Nat2Z.is_nonneg b)) as E.
    rewrite Nat2Z.id in E. unfold zeros, HeightSteps.zeros. rewrite E.
    apply Z.mod_divide;[apply PolynomialRows.nonzero|assumption].
  - intros n Q U. exact (proj2 (Nat2Z.inj_le _ _) (H n Q U)).
Qed.

Theorem first_law : FirstLaw.
Proof.
  split;[|split];apply from_floor.
  - unfold later,HeightSteps.later;apply Nat.ltb_lt;vm_compute;reflexivity.
  - exact ThreePrices.start4.
  - vm_compute;reflexivity.
  - unfold later,HeightSteps.later;apply Nat.ltb_lt;vm_compute;reflexivity.
  - exact ThreePrices.start6.
  - vm_compute;reflexivity.
  - unfold later,HeightSteps.later;apply Nat.ltb_lt;vm_compute;reflexivity.
  - exact ThreePrices.start8.
  - vm_compute;reflexivity.
Qed.

Theorem price_law : PriceLaw.
Proof.
  intro d. split;[exact (ThreePrices.price4 d)|].
  split;[exact (ThreePrices.price6 d)|exact (ThreePrices.price8 d)].
Qed.

Lemma foil k c d n : HeightSteps.cheap k c d (Z.of_nat n)=true -> cheap k c d n.
Proof.
  unfold HeightSteps.cheap. rewrite !Bool.andb_true_iff,!Z.ltb_lt,Z.eqb_eq,Z.mod_divide
    by apply PolynomialRows.nonzero.
  pose proof (HeightSteps.read k (Z.of_nat n) (Nat2Z.is_nonneg n)) as E.
  rewrite Nat2Z.id in E. intros [[L C] D]. split.
  - unfold later,HeightSteps.later. lia.
  - unfold both,zeros,deny,reaches,HeightSteps.zeros. rewrite E. split;[assumption|lia].
Qed.

Theorem cheap_law : CheapLaw.
Proof. split;[|split];apply foil;vm_compute;reflexivity. Qed.

Theorem relay_law : RelayLaw.
Proof.
  intros k d c pos a b n l h.
  exact (HeightSteps.chain k d c a b n l (proj1 (power_law n k) h)).
Qed.

Theorem start_law : StartLaw.
Proof.
  split.
  - apply (HeightSteps.high _ _ _ _ ThreePrices.start6). vm_compute;split;discriminate.
  - apply (HeightSteps.high _ _ _ _ ThreePrices.start8). vm_compute;split;discriminate.
Qed.

Lemma split_at k c (B:forall n,later k n -> RowScale.hit n k -> reaches k c n) :
  forall n, widthCost n k <-> n=2*k+1 \/ high k c n.
Proof.
  intro n. rewrite (power_law n k). unfold full. split.
  - intro H. destruct (Nat.eq_dec n (2*k+1)) as [L|Q];[now left|right].
    pose proof (proj1 (ShortPrice.half_count n k H)) as L.
    assert (V:later k n) by (unfold later,HeightSteps.later;lia). split;[exact V|].
    pose proof (B n V H) as R. destruct H as [_ [b E]]. exists b. split;[|exact E].
    unfold reaches,PolynomialRows.bits,HeightSteps.total in R.
    rewrite E in R. unfold OddArithmetic.power in R. rewrite Nat2Z.inj_pow in R.
    apply (proj2 (Z.pow_le_mono_r_iff 2 (Z.of_nat c) (Z.of_nat b)
      ltac:(lia) ltac:(lia))) in R. lia.
  - intros [->|[L [b [_ H]]]];[apply RowScale.halfway|].
    split;[unfold later,HeightSteps.later in L;lia|now exists b].
Qed.

Theorem map_law : MapLaw.
Proof.
  intros n k L. unfold leN in L. unfold iffP,either,tailCase,both,eqN.
  destruct (boundary_law n) as [B0 B1]. destruct (exceptional_law n) as [B2 B3].
  destruct (odd_law n) as [B5 [B7 B9]].
  pose proof (split_at 4 26 ThreePrices.large4 n) as B4.
  pose proof (split_at 6 72 ThreePrices.large6 n) as B6.
  pose proof (split_at 8 101 ThreePrices.large8 n) as B8.
  unfold iffP,either,eqN,leN in *.
  do 10 (destruct k as [|k];[cbn [expected];intuition discriminate|]). lia.
Qed.

Lemma separate n k : expected n k -> ~tailCase n k.
Proof.
  intros H [[E [L _]]|[[E [L _]]|[E [L _]]]];
    unfold eqN in E; subst k;cbn [expected] in H;unfold later,HeightSteps.later in L;lia.
Qed.

Theorem obstruction_law : ObstructionLaw.
Proof.
  intros n k L. pose proof (map_law n k L) as M. pose proof (separate n k) as D.
  unfold iffP,either,deny in *. tauto.
Qed.
