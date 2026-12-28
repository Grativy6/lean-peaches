From Stdlib Require Import Arith ZArith PeanoNat Lia.
Require PublicCounter RowScale ShiftedRow TwinLag OddSpacing WorstStart
  TriggerDigits FirstTrigger ReadTable.
Open Scope nat_scope.

Definition allN (p:nat->Prop) := forall n,p n.
Definition someN (p:nat->Prop) := exists n,p n.
Definition both (p q:Prop) := p /\ q.
Definition given (p q:Prop) := p -> q.
Definition iffP (p q:Prop) := p <-> q.
Definition deny (p:Prop) := ~p.
Definition eqN (a b:nat) := a=b.
Definition leN (a b:nat) := a<=b.
Definition ltN (a b:nat) := a<b.
Definition addN (a b:nat) := a+b.
Definition subN (a b:nat) := a-b.
Definition pow := PublicCounter.pow.
Definition level (k:nat) := Nat.log2 k - 1.
Definition block := TwinLag.block.
Definition gap := TwinLag.stride.
Definition step := OddSpacing.space.
Definition widthAt (a:nat) := 2*a+2.
Definition phase (t:nat) := t mod 4.
Definition digit := TriggerDigits.digit.
Definition roundUp := FirstTrigger.above.
Definition waitFor := FirstTrigger.offset.
Definition fits := OddSpacing.fits.
Definition natural k n q t b :=
  ReadTable.natural k n q t mod pow b=RowScale.ways (n+q*t) k mod pow b.
Definition straightAt k n q t := OddSpacing.forecast k n q t=PublicCounter.row (n+q*t) (S k).
Definition corrected m a k n t q :=
  (PublicCounter.unit (2*a+3) | OddSpacing.difference k n q t-OddSpacing.correction m a k n t)%Z.
Definition pairAt k n q t d x y :=
  (OddSpacing.forecast k n q t mod PublicCounter.unit d=Z.of_nat x /\
   PublicCounter.row (n+q*t)%nat (S k) mod PublicCounter.unit d=Z.of_nat y)%Z.

Definition valid : nat -> nat -> Prop :=
  fun m k => both (leN (block m) k) (ltN k (addN (block m) (block m)))
.

Definition contains : nat -> nat -> Prop :=
  fun x r => allN (fun j => leN (digit r j) (digit x j))
.

Definition active : nat -> Prop :=
  fun t => leN 2 (phase t)
.

Definition keyAt : nat -> nat -> nat -> Prop :=
  fun m k n => contains (subN (addN n (pow m)) 1) (subN k (block m))
.

Definition uniform : nat -> nat -> nat -> nat -> Prop :=
  fun k q b s => allN (fun n => given (leN s n) (allN (fun t => fits k n q t b)))
.

Definition miss : nat -> nat -> nat -> nat -> nat -> nat -> Prop :=
  fun m a k n t u => deny (fits k n (step m a u) t (addN (widthAt a) 1))
.

Definition within : nat -> nat -> nat -> nat -> nat -> nat -> nat -> Prop :=
  fun m a k t u s w => allN (fun n => given (leN s n)
    (someN (fun j => both (leN j w) (miss m a k (addN n j) t u))))
.

Definition LevelLaw : Prop :=
  allN (fun k => given (leN 2 k) (valid (level k) k))
.

Definition NaturalLaw : Prop :=
  allN (fun k => allN (fun n => allN (fun q => allN (fun t => allN (fun b =>
    iffP (fits k n q t b) (natural k n q t b))))))
.

Definition PrecisionLaw : Prop :=
  allN (fun m => allN (fun a => allN (fun k => allN (fun b => allN (fun s =>
    given (valid m k) (iffP (uniform k (gap m a) b s) (leN b (widthAt a))))))))
.

Definition OddLaw : Prop :=
  allN (fun m => allN (fun a => allN (fun k => allN (fun b => allN (fun s => allN (fun u =>
    given (valid m k) (iffP (uniform k (step m a u) b s) (leN b (widthAt a)))))))))
.

Definition StraightLaw : Prop :=
  allN (fun n => allN (fun q => allN (fun t => both (straightAt 1 n q t) (straightAt 0 n q t))))
.

Definition RepairLaw : Prop :=
  allN (fun m => allN (fun a => allN (fun k => allN (fun n => allN (fun t => allN (fun u =>
    given (valid m k) (corrected m a k n t (step m a u))))))))
.

Definition DigitsLaw : Prop :=
  allN (fun m => allN (fun a => allN (fun k => allN (fun n => allN (fun t => allN (fun u =>
    given (valid m k) (iffP (miss m a k n t u) (both (active t) (keyAt m k n)))))))))
.

Definition PowerLaw : Prop :=
  allN (fun m => allN (fun a => allN (fun n => allN (fun t => allN (fun u =>
    iffP (miss m a (block m) n t u) (active t))))))
.

Definition WindowLaw : Prop :=
  allN (fun m => allN (fun a => allN (fun k => allN (fun t => allN (fun u =>
    allN (fun s => allN (fun w => given (valid m k) (iffP (within m a k t u s w)
      (both (active t) (leN (subN k (block m)) w))))))))))
.

Definition RoundLaw : Prop :=
  allN (fun b => allN (fun x => allN (fun r => given (ltN r (pow b))
    (both (leN x (roundUp b x r)) (both (contains (roundUp b x r) r)
      (allN (fun z => given (leN x z) (given (contains z r) (leN (roundUp b x r) z)))))))))
.

Definition FirstLaw : Prop :=
  allN (fun m => allN (fun a => allN (fun k => allN (fun n => allN (fun t => allN (fun u =>
    given (valid m k) (given (active t)
      (both (leN (waitFor m k n) (subN k (block m)))
       (both (miss m a k (addN n (waitFor m k n)) t u)
        (allN (fun j => given (ltN j (waitFor m k n)) (deny (miss m a k (addN n j) t u)))))))))))))
.

Definition PairLaw : Prop :=
  both (pairAt 16 17 128 2 8 239 239) (pairAt 16 17 128 2 9 495 239)
.

Definition DelayLaw : Prop :=
  both (eqN (waitFor 2 14 21) 6)
    (both (pairAt 14 21 64 2 9 144 144)
     (both (pairAt 14 27 64 2 9 348 92) (pairAt 14 27 64 4 9 508 508)))
.

Theorem level_law : LevelLaw.
Proof.
  intros k L. unfold leN in L. unfold valid,both,block,TwinLag.block,level,leN,ltN,addN.
  assert (P:1<=Nat.log2 k) by (apply (proj1 (Nat.log2_le_pow2 k 1 ltac:(lia)));exact L).
  replace (S (Nat.log2 k-1)) with (Nat.log2 k) by lia.
  pose proof (Nat.log2_spec k ltac:(lia)) as J. unfold PublicCounter.pow. rewrite Nat.pow_succ_r' in J;lia.
Qed.
Theorem natural_law : NaturalLaw.
Proof. exact ReadTable.fits_ok. Qed.
Lemma upper m k : valid m k -> k<2*block m.
Proof. unfold valid,both,ltN,addN. lia. Qed.

Theorem precision_law : PrecisionLaw.
Proof.
  intros m a k b s H. pose proof (WorstStart.exact_odd m a k b s 0 (proj1 H) (upper _ _ H)) as D.
  unfold OddSpacing.space in D. rewrite Nat.mul_1_r in D. exact D.
Qed.
Theorem odd_law : OddLaw.
Proof. intros m a k b s u H. exact (WorstStart.exact_odd m a k b s u (proj1 H) (upper _ _ H)). Qed.
Theorem straight_law : StraightLaw.
Proof. intros n q t. split;apply ReadTable.straight;lia. Qed.
Theorem repair_law : RepairLaw.
Proof. intros m a k n t u H. exact (OddSpacing.odd_stride m a n k t u (upper _ _ H)). Qed.
Theorem digits_law : DigitsLaw.
Proof.
  intros m a k n t u H. unfold miss.
  replace (addN (widthAt a) 1) with (2*a+3) by (unfold addN,widthAt;lia).
  exact (TriggerDigits.flips m a n k t u (proj1 H) (upper _ _ H)).
Qed.
Theorem power_law : PowerLaw.
Proof.
  intros m a n t u. assert (P:0<block m) by apply PublicCounter.power.
  assert (V:valid m (block m)) by (unfold valid,both,leN,ltN,addN;lia).
  split;[intro D;exact (proj1 (proj1 (digits_law _ _ _ _ _ _ V) D))|].
  intro Y. apply (proj2 (digits_law m a _ n t u V)). split;[exact Y|].
  unfold keyAt,contains,allN,leN,subN,digit,TriggerDigits.digit.
  rewrite Nat.sub_diag. intro j. rewrite Nat.Div0.div_0_l. apply Nat.le_0_l.
Qed.
Theorem window_law : WindowLaw.
Proof.
  intros m a k t u s w H. unfold within,miss.
  replace (addN (widthAt a) 1) with (2*a+3) by (unfold addN,widthAt;lia).
  exact (WorstStart.exact_window m a k t u s w (proj1 H) (upper _ _ H)).
Qed.
Theorem round_law : RoundLaw.
Proof. exact FirstTrigger.least. Qed.
Theorem first_law : FirstLaw.
Proof.
  intros m a k n t u H L. unfold miss.
  replace (addN (widthAt a) 1) with (2*a+3) by (unfold addN,widthAt;lia).
  destruct (FirstTrigger.earliest m a k n t u (proj1 H) (upper _ _ H) L) as [G [D R]].
  split;[exact G|split;[exact D|]]. intros j J N. exact (N (R j J)).
Qed.

Theorem pair_law : PairLaw.
Proof.
  unfold PairLaw,both,pairAt,OddSpacing.forecast,TwinLag.step.
  rewrite <- !ReadTable.read. vm_compute. repeat split;reflexivity.
Qed.
Theorem delay_law : DelayLaw.
Proof.
  unfold DelayLaw,both,pairAt,OddSpacing.forecast,TwinLag.step.
  rewrite <- !ReadTable.read. vm_compute. repeat split;reflexivity.
Qed.
