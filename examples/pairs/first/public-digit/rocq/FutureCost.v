From Stdlib Require Import Arith PeanoNat ZArith Lia.
Require BranchCount PriceKit Roster TwoStarts SeparateCosts NextSlope Forever EdgeRule
  TwinLag TriggerDigits PublicCounter AddressSum OddSpacing LampClock ShortLamp SevenTicks.

Definition allN (p:nat->Prop) := forall n,p n.
Definition both (p q:Prop) := p /\ q.
Definition either (p q:Prop) := p \/ q.
Definition iffP (p q:Prop) := p <-> q.
Definition given (p q:Prop) := p -> q.
Definition deny (p:Prop) := ~p.
Definition eqN (a b:nat) := a=b.
Definition leN (a b:nat) := a<=b.
Definition ltN (a b:nat) := a<b.
Definition inc := S.
Definition addN (a b:nat) := a+b.
Definition subN (a b:nat) := a-b.
Definition timesN (a b:nat) := a*b.
Definition cap := PublicCounter.pow.
Definition ends j y := Nat.divide (cap j) y.
Definition futures := Roster.size.
Definition privateCost := PriceKit.cost.
Definition lampCost := PriceKit.glow.
Definition sameWidth k b y := PriceKit.cost k b b y.
Definition splits := TwoStarts.splits.
Definition mixed := Roster.splitCount 14 11.
Definition locked := Roster.locked 14 11.
Definition block := TwinLag.block.
Definition digit := TriggerDigits.digit.
Definition border := EdgeRule.border.
Definition atOrder k m a n v := AddressSum.order v (NextSlope.slope k m a n).
Definition onBranch k m a n b y := AddressSum.count k m a n b (Z.of_nat y).
Definition accepts k d y n := AddressSum.matches k d (Z.of_nat y) n.
Definition missing k m a n t :=
  AddressSum.matches k (border a+2) (EdgeRule.missing k a n) (n+TwinLag.stride m a*t)=0.
Definition numberWindow := SevenTicks.solves.
Definition lightWindow := ShortLamp.tells.
Definition flash := LampClock.flash.
Definition within (n q:nat) := n mod q.

Definition valid : nat -> nat -> Prop :=
  fun m k => both (leN (block m) k) (ltN k (timesN 2 (block m)))
.

Definition hit : nat -> nat -> nat -> Prop :=
  fun k m n => allN (fun j => leN (digit (subN k (block m)) j)
    (digit (subN (addN n (cap m)) 1) j))
.

Definition full : nat -> nat -> nat -> nat -> Prop :=
  fun k m a n => allN (fun b => allN (fun y => given (leN (border a) b)
    (eqN (onBranch k m a n b y)
      (timesN (cap (subN (border a) a)) (accepts k (border a) y n)))))
.

Definition steady : nat -> nat -> nat -> nat -> Prop :=
  fun k j count bits => allN (fun b => allN (fun y => allN (fun c =>
    given (leN j b) (given (ends j y) (both (eqN (futures k b b y) count)
      (iffP (sameWidth k b y c) (leN bits c)))))))
.

Definition RecordLaw : Prop :=
  allN (fun k => allN (fun b => allN (fun d => allN (fun y => allN (fun c =>
    given (ltN 0 k) (given (ltN 0 d)
      (iffP (privateCost k b d y c) (leN (futures k b d y) (cap c)))))))))
.

Definition LampLaw : Prop :=
  allN (fun k => allN (fun b => allN (fun d => allN (fun y => allN (fun c =>
    given (ltN 0 k) (given (ltN 0 d)
      (iffP (lampCost k b d y c) (privateCost k b d y c))))))))
.

Definition DirectionLaw : Prop :=
  allN (fun k => allN (fun b => allN (fun d => allN (fun y =>
    given (ltN 0 k) (given (ltN 0 d)
      (both (leN (futures k (inc b) d y) (futures k b d y))
        (both (leN (futures k b d y) (futures k b (inc d) y))
          (leN (futures k b (inc d) y) (timesN 2 (futures k b d y))))))))))
.

Definition PriceLaw : Prop :=
  allN (fun k => allN (fun b => allN (fun d => allN (fun y => allN (fun c =>
    given (ltN 0 k) (given (ltN 0 d)
      (both (given (privateCost k b d y c) (privateCost k (inc b) d y c))
        (both (given (privateCost k b (inc d) y c) (privateCost k b d y c))
          (given (privateCost k b d y c) (privateCost k b (inc d) y (inc c)))))))))))
.

Definition OriginalLaw : Prop :=
  allN (fun c =>
    both (iffP (sameWidth 14 11 0 c) (leN 7 c))
     (both (iffP (sameWidth 14 12 0 c) (leN 6 c)) (iffP (sameWidth 14 12 2048 c) (leN 8 c))))
.

Definition CountLaw : Prop :=
  both (eqN (futures 14 11 11 0) 124) (both (eqN (futures 14 11 12 0) 248)
    (both (eqN (futures 14 12 11 0) 31) (both (eqN (futures 14 12 12 0) 60)
      (both (eqN (futures 14 12 11 2048) 95) (eqN (futures 14 12 12 2048) 188)))))
.

Definition SixLaw : Prop :=
  allN (fun c =>
    both (iffP (privateCost 14 11 11 0 c) (leN 7 c))
     (both (iffP (privateCost 14 11 12 0 c) (leN 8 c))
      (both (iffP (privateCost 14 12 11 0 c) (leN 5 c))
       (both (iffP (privateCost 14 12 12 0 c) (leN 6 c))
        (both (iffP (privateCost 14 12 11 2048 c) (leN 7 c))
              (iffP (privateCost 14 12 12 2048 c) (leN 8 c)))))))
.

Definition TransferLaw : Prop :=
  both (eqN mixed 2) (both (eqN (locked 0) 29) (eqN (locked 2048) 93))
.

Definition NamesLaw : Prop :=
  allN (fun n => iffP (splits n)
    (either (eqN n (addN (timesN 10 1024) 8)) (eqN n (addN (timesN 13 1024) 7))))
.

Definition ZeroLaw : Prop :=
  steady 14 12 60 6
.

Definition ThreeLaw : Prop :=
  steady 3 6 17 5
.

Definition SevenLaw : Prop :=
  steady 7 9 167 8
.

Definition EighteenLaw : Prop :=
  steady 18 10 168 8
.

Definition DoubleLaw : Prop :=
  allN (fun k => allN (fun m => allN (fun a => allN (fun n =>
    given (valid m k) (given (atOrder k m a n (border a))
      (iffP (atOrder k m (inc a) n (inc (border a))) (deny (hit k m n))))))))
.

Definition EdgeLaw : Prop :=
  allN (fun k => allN (fun m => allN (fun a => allN (fun n =>
    given (valid m k) (given (atOrder k m a n (border a))
      (iffP (full k m a n) (deny (hit k m n))))))))
.

Definition AbsentLaw : Prop :=
  allN (fun k => allN (fun m => allN (fun a => allN (fun n =>
    given (valid m k) (given (atOrder k m a n (border a))
      (given (hit k m n) (allN (fun t => missing k m a n t))))))))
.

Definition PairLaw : Prop :=
  both (both (atOrder 3 0 0 5 1) (deny (full 3 0 0 5)))
    (both (atOrder 14 2 0 17 1) (full 14 2 0 17))
.

Definition TurnLaw : Prop :=
  allN (fun n => iffP
    (deny (iffP (flash n) (flash (addN n (timesN 16 1024)))))
    (splits (within n (timesN 16 1024))))
.

Definition LampWindowLaw : Prop :=
  allN (fun t => iffP (lightWindow t) (leN (inc (timesN 13 1024)) t))
.

Definition NumericLaw : Prop :=
  allN (fun d => allN (fun t => given (leN 9 d)
    (iffP (numberWindow d t) (leN 7 t))))
.

Definition PrecisionLaw : Prop :=
  allN (fun d => iffP (numberWindow d 7) (leN 9 d))
.

Theorem record_law : RecordLaw.
Proof. exact PriceKit.size_test. Qed.
Theorem lamp_law : LampLaw.
Proof. exact PriceKit.light_test. Qed.
Theorem direction_law : DirectionLaw.
Proof.
  intros k b d y P _. split.
  - exact (SeparateCosts.public k b d y P).
  - exact (SeparateCosts.future k b d y P).
Qed.
Theorem price_law : PriceLaw.
Proof. exact SeparateCosts.price. Qed.
Theorem original_law : OriginalLaw.
Proof.
  intro c. destruct (Roster.six_costs c) as (a&_&_&d&_&g).
  exact (conj a (conj d g)).
Qed.
Theorem count_law : CountLaw.
Proof. exact Roster.six_counts. Qed.
Theorem six_law : SixLaw.
Proof. exact Roster.six_costs. Qed.
Theorem transfer_law : TransferLaw.
Proof. exact Roster.split_counts. Qed.
Theorem names_law : NamesLaw.
Proof. exact TwoStarts.addresses. Qed.

Lemma uniform_cost k j number bits (P:0<k) (J:0<j)
    (H:Forever.holds k j j number) (N:0<number) (E:Nat.log2_up number=bits) :
    steady k j number bits.
Proof.
  intros b y c L D. unfold leN in L.
  pose proof (Forever.count_at k j number P H b y L D) as G. split;[exact G|].
  subst bits. exact (Roster.charge k b b y c number P ltac:(lia) G N).
Qed.
Theorem zero_law : ZeroLaw.
Proof. exact (uniform_cost 14 12 60 6 ltac:(lia) ltac:(lia) Forever.fourteen ltac:(lia) eq_refl). Qed.
Theorem three_law : ThreeLaw.
Proof. exact (uniform_cost 3 6 17 5 ltac:(lia) ltac:(lia) Forever.three ltac:(lia) eq_refl). Qed.
Theorem seven_law : SevenLaw.
Proof. exact (uniform_cost 7 9 167 8 ltac:(lia) ltac:(lia) Forever.seven ltac:(lia) eq_refl). Qed.
Theorem eighteen_law : EighteenLaw.
Proof. exact (uniform_cost 18 10 168 8 ltac:(lia) ltac:(lia) Forever.eighteen ltac:(lia) eq_refl). Qed.

Theorem double_law : DoubleLaw.
Proof.
  intros k m a n [A L] D.
  exact (iff_trans (NextSlope.boundary k m a n L D) (EdgeRule.control m k n A)).
Qed.
Theorem edge_law : EdgeLaw.
Proof. intros k m a n [A L] D. exact (EdgeRule.exact_rule k m a n A L D). Qed.
Theorem absent_law : AbsentLaw.
Proof. intros k m a n [A L]. exact (EdgeRule.absent k m a n A L). Qed.

Lemma endpoint k m a n v s :
  (BranchCount.value k (n+TwinLag.stride m a)-BranchCount.value k n=(2*s+1)*PublicCounter.unit v)%Z ->
    atOrder k m a n v.
Proof. rewrite !BranchCount.value_ok. intro H. exists s. exact H. Qed.

Theorem pair_law : PairLaw.
Proof.
  assert (H:atOrder 3 0 0 5 1) by (apply (endpoint 3 0 0 5 1 9%Z);vm_compute;reflexivity).
  assert (V:atOrder 14 2 0 17 1) by (apply (endpoint 14 2 0 17 1 6575999%Z);vm_compute;reflexivity).
  assert (I:valid 0 3) by (vm_compute;lia).
  assert (J:valid 2 14) by (vm_compute;lia).
  assert (D:hit 3 0 5).
  { apply (proj1 (TriggerDigits.marker_iff 0 3 5 ltac:(vm_compute;lia))). vm_compute;reflexivity. }
  split;split;try assumption.
  - intro Z. exact (proj1 (edge_law 3 0 0 5 I H) Z D).
  - apply (proj2 (edge_law 14 2 0 17 J V)).
    intro C. specialize (C 1). vm_compute in C;lia.
Qed.

Theorem turn_law : TurnLaw.
Proof.
  intro n. unfold iffP,deny,flash,splits,addN,timesN,within.
  rewrite !LampClock.read,Nat2Z.inj_add,TwoStarts.addresses.
  change (~(LampClock.on (Z.of_nat n)<->LampClock.on (Z.of_nat n+16384)%Z) <->
    (n mod (16*1024)=10*1024+8 \/ n mod (16*1024)=13*1024+7)).
  rewrite LampClock.opposite.
  pose proof (Nat2Z.inj_mod n (16*1024)) as E.
  change (Z.of_nat (n mod (16*1024))=Z.of_nat n mod 16384)%Z in E.
  rewrite <- E. lia.
Qed.

Theorem lamp_window_law : LampWindowLaw.
Proof. exact ShortLamp.exact_window. Qed.

Theorem numeric_law : NumericLaw.
Proof. exact SevenTicks.ticks. Qed.

Theorem precision_law : PrecisionLaw.
Proof. exact SevenTicks.exact_precision. Qed.
