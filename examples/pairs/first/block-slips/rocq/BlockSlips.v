From Stdlib Require Import Arith List Bool Lia PeanoNat.
Require PrefixRead TightSlots ChangedNames SharedEnds SumTools Reach Budget RealStart Words.

Definition Word := PrefixRead.Word.
Definition allN (f:nat->Prop) := forall i,f i.
Definition allWords (f:Word->Prop) := forall x,f x.
Definition both (p q:Prop) := p /\ q.
Definition given (p q:Prop) := p -> q.
Definition iffP (p q:Prop) := p <-> q.
Definition eqN (a b:nat) := a=b.
Definition ltN (a b:nat) := a<b.
Definition leN (a b:nat) := a<=b.
Definition plus (a b:nat) := a+b.
Definition sub (a b:nat) := a-b.
Definition mul (a b:nat) := a*b.
Definition half (a:nat) := a/2.
Definition remN (a b:nat) := a mod b.
Definition low := RealStart.lo.
Definition high := RealStart.hi.
Definition accepts := RealStart.accepts.
Definition known := RealStart.known.
Definition whole := RealStart.whole.
Definition phase := RealStart.phase.
Definition offset := RealStart.offset.
Definition physical := RealStart.physical.
Definition early := PrefixRead.early.
Definition narrow := PrefixRead.narrow.
Definition work := PrefixRead.works.
Definition possible := PrefixRead.possible.
Definition twoPass := RealStart.two_pass.
Definition small := PrefixRead.small.
Definition sameSlot := TightSlots.same_slot.
Definition original := Words.original.
Definition cost := ChangedNames.cost.
Definition limited := SharedEnds.limited.
Definition ends := SharedEnds.front.
Definition tail := PrefixRead.tail.
Definition budget := Budget.budget.
Definition make := Budget.assign.
Definition unpack := Words.unpack.
Definition pow2 (b:nat) := 2^b.
Definition divN (a b:nat) := a/b.

Definition space : nat -> nat -> nat :=
  fun s k => sub 17 (mul k (sub s 17))
.

Definition bill : nat -> nat :=
  fun s => plus (plus (plus (plus 17 (space s 2)) (space s 4)) (space s 6)) (space s 8)
.

Definition extra : nat -> nat :=
  fun p => plus p (half (plus p 1))
.

Definition few : nat -> nat -> Prop :=
  fun q r => both (ltN r q) (leN (mul 2 (sub q r)) r)
.

Definition usable : nat -> Prop :=
  fun e => both (leN 2 e) (leN e 9)
.

Definition StartLaw : Prop :=
  allN (fun x => iffP (accepts x) (both (leN low x) (leN x high)))
.

Definition GridLaw : Prop :=
  allN (fun i => allN (fun j => given (ltN i 17) (given (ltN j 17)
    (both (accepts (phase i j)) (both (eqN (remN (offset (phase i j)) 17) i)
    (eqN (divN (offset (phase i j)) 17) j))))))
.

Definition LabelsLaw : Prop :=
  allN (fun m => both (iffP (known m) (leN 17 m)) (iffP (whole m) (leN 289 m)))
.

Definition BitsLaw : Prop :=
  allN (fun b => both (iffP (known (pow2 b)) (leN 5 b)) (iffP (whole (pow2 b)) (leN 9 b)))
.

Definition TranslationLaw : Prop :=
  allN (fun s => allN (fun r => allWords (fun f => allWords (fun g =>
    iffP (physical s r f g) (work 289 17 s r f g)))))
.

Definition SpanLaw : Prop :=
  allN (fun n => allN (fun q => allWords (fun f => iffP (early n q f) (narrow n q f))))
.

Definition PairLaw : Prop :=
  allN (fun n => allN (fun q => allN (fun p => allN (fun r => given (ltN 0 q)
    (iffP (possible n q p r) (both (leN n (mul p q)) (leN n (mul p r))))))))
.

Definition PrefixLaw : Prop :=
  allN (fun a => allN (fun b =>
    iffP (twoPass a b) (both (leN 5 a) (leN 9 (plus a b)))))
.

Definition OriginalLaw : Prop :=
  allN (fun r => iffP (original r) (leN 17 r))
.

Definition RigidLaw : Prop :=
  allN (fun p => allN (fun q => allWords (fun f => given (ltN 0 q)
    (given (small (mul p q) p f) (given (early (mul p q) q f) (sameSlot p q f))))))
.

Definition EditsLaw : Prop :=
  allN (fun p => allN (fun q => allN (fun s => allN (fun r =>
    allWords (fun f => allWords (fun g => given (work (mul p q) q s r f g)
      (leN (mul p (sub q r)) (cost p q f))))))))
.

Definition SparesLaw : Prop :=
  allN (fun p => allN (fun q => allN (fun s => allN (fun r =>
    given (few q r) (iffP (limited p q s r) (leN (extra p) s))))))
.

Definition EndsLaw : Prop :=
  allN (fun p => allN (fun q => allN (fun r => given (few q r)
    (both (work (mul p q) q (extra p) r (ends p q r) (tail r))
          (eqN (cost p q (ends p q r)) (mul p (sub q r)))))))
.

Definition MinimumLaw : Prop :=
  allN (fun s => iffP (possible 289 17 s 16) (leN 19 s))
.

Definition TradeLaw : Prop :=
  allN (fun s => allN (fun m =>
    iffP (budget s m) (both (leN 19 s) (leN (bill s) m))))
.

Definition BuildLaw : Prop :=
  allN (fun e => given (usable e)
    (both (physical (plus 17 e) 16 (make e) (tail 16))
      (eqN (cost 17 17 (make e)) (bill (plus 17 e)))))
.

Definition ReadLaw : Prop :=
  allN (fun e => given (usable e)
    (both (both (eqN (make e 144) 8) (eqN (make e 145) 8))
      (allN (fun x => given (ltN x 289)
        (eqN (unpack e (make e x) (remN x 16)) x)))))
.

Definition PricesLaw : Prop :=
  both (eqN (bill 19) 45) (both (eqN (bill 20) 33) (both (eqN (bill 21) 27)
    (both (eqN (bill 22) 24) (both (eqN (bill 23) 22) (both (eqN (bill 24) 20)
      (both (eqN (bill 25) 18) (eqN (bill 26) 17)))))))
.

Theorem start_law : StartLaw.
Proof.
  exact RealStart.where_start.
Qed.

Theorem grid_law : GridLaw.
Proof.
  exact RealStart.coordinate.
Qed.

Theorem labels_law : LabelsLaw.
Proof.
  intro m. split;[apply RealStart.plan_price|apply RealStart.plain].
Qed.

Theorem bits_law : BitsLaw.
Proof.
  exact RealStart.bits.
Qed.

Theorem translation_law : TranslationLaw.
Proof.
  exact RealStart.translate.
Qed.

Theorem span_law : SpanLaw.
Proof.
  exact PrefixRead.early_iff.
Qed.

Theorem pair_law : PairLaw.
Proof.
  exact PrefixRead.together.
Qed.

Theorem prefix_law : PrefixLaw.
Proof.
  exact RealStart.price.
Qed.

Theorem original_law : OriginalLaw.
Proof.
  exact Words.old_price.
Qed.

Theorem rigid_law : RigidLaw.
Proof.
  exact TightSlots.forced.
Qed.

Theorem edits_law : EditsLaw.
Proof.
  intros p q s r f g H. exact (ChangedNames.edits p q s r f g H).
Qed.

Theorem spares_law : SparesLaw.
Proof.
  intros p q s r [A B]. exact (SharedEnds.trade p q s r A B).
Qed.

Theorem ends_law : EndsLaw.
Proof.
  intros p q r [A B]. exact (conj (SharedEnds.ready p q r A B) (SharedEnds.attained p q r A B)).
Qed.

Theorem minimum_law : MinimumLaw.
Proof.
  exact Words.cheap.
Qed.

Theorem trade_law : TradeLaw.
Proof.
  exact Budget.optimum.
Qed.

Theorem build_law : BuildLaw.
Proof.
  exact Words.explicit.
Qed.

Theorem read_law : ReadLaw.
Proof.
  exact Words.exact.
Qed.

Theorem prices_law : PricesLaw.
Proof.
  repeat split;reflexivity.
Qed.
