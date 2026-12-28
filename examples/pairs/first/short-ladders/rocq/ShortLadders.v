From Stdlib Require Import Arith List.
Require RowScale OddArithmetic FlatRoster Separate Survivors Bands SixBits Reach Forever ByteWords.
Definition Batch := list nat.
Definition allS (p:Batch->Prop) := forall s, NoDup s -> p s.
Definition belongs (x:nat) (s:Batch) := In x s.
Definition size := @length nat.
Definition allN (p:nat->Prop) := forall x,p x.
Definition someN (p:nat->Prop) := exists x,p x.
Definition given (p q:Prop) := p->q.
Definition both (p q:Prop) := p /\ q.
Definition deny (p:Prop) := ~p.
Definition iffP (p q:Prop) := p<->q.
Definition eqN (x y:nat) := x=y.
Definition leN (x y:nat) := x<=y.
Definition ltN (x y:nat) := x<y.
Definition addN (x y:nat) := x+y.
Definition subN (x y:nat) := x-y.
Definition mulN (x y:nat) := x*y.
Definition minN := Nat.min.
Definition remN := Nat.modulo.
Definition pow2 := OddArithmetic.power.
Definition powN := Nat.pow.
Definition next := S.
Definition lg := Nat.log2.
Definition dv := Nat.divide.
Definition bin := FlatRoster.bin.
Definition ways := RowScale.ways.
Definition hit := RowScale.hit.
Definition fee := Survivors.fee.
Definition distinctLow := Separate.apart.
Definition level := SixBits.level.
Definition pop := Reach.population.
Definition popList := map pop (seq 0 7).
Definition words := Forever.bytes.
Definition listed (a:nat) := In a words.
Definition unique := NoDup words.
Definition lengthN := length words.
Definition ns := @nil nat.
Definition put := @cons nat.
Definition same (xs ys:list nat) := xs=ys.

Definition ticket : nat -> nat -> nat :=
  fun k w => addN (mulN (subN k 1) w) (fee k)
.

Definition start : nat -> nat :=
  fun k => addN (mulN k (next (lg (subN k 1)))) (fee k)
.

Definition height : nat -> nat -> nat :=
  fun k j => addN (start k) (mulN (subN k 1) (subN (pow2 j) 1))
.

Definition bill : nat -> nat -> nat :=
  fun k j => addN (mulN k (start k)) (mulN (mulN k (subN k 1)) j)
.

Definition through : nat -> nat -> Batch -> Prop :=
  fun k m s => allN (fun n => given (belongs n s) (both (leN n m) (hit n k)))
.

Definition sparse : nat -> Prop :=
  fun k => someN (fun a => someN (fun b => allN (fun m => allS (fun s =>
    given (through k m s) (leN (size s) (addN a (mulN b (lg (lg m)))))))))
.

Definition falls : nat -> nat -> nat -> Prop :=
  fun n k d => dv (pow2 d) (ways n k)
.

Definition series : nat -> nat -> nat -> nat -> Prop :=
  fun b d m a => someN (fun n => both (ltN b n) (both (eqN (remN n m) a) (falls n 18 d)))
.

Definition atMost : nat -> nat -> nat -> Prop :=
  fun b d c => allS (fun s => given
    (allN (fun a => given (belongs a s) (series b d 64 a))) (leN (size s) c))
.

Definition inside : nat -> nat -> Prop :=
  fun b d => allN (fun n => given (ltN b n) (given (falls n 18 d) (listed (remN n 256))))
.

Definition EventLaw : Prop :=
  allN (fun k => allN (fun n =>
    iffP (hit n k) (both (ltN k n) (someN (fun j => eqN (ways n k) (pow2 j))))))
.

Definition ThresholdLaw : Prop :=
  allN (fun k =>
    iffP (sparse k) (leN 2 k))
.

Definition BlocksLaw : Prop :=
  allN (fun n => allN (fun k => allN (fun a =>
    given (ltN 0 a) (given (leN (mulN k a) n) (
    leN (powN a k) (bin n k))))))
.

Definition WordsLaw : Prop :=
  allN (fun k => allN (fun w => given (leN 2 k) (
    allS (fun s => given (distinctLow w s) (given (allN (fun x => given (belongs x s) (falls x k (ticket k w)))) (
    leN (size s) k))))))
.

Definition BandLaw : Prop :=
  allN (fun k => allN (fun t => allN (fun h =>
    given (leN 2 k) (given (leN (addN (start k) (mulN (subN k 1) h)) t) (allS (fun s =>
    given (allN (fun n => given (belongs n s) (both (leN (pow2 t) n) (both (ltN n (pow2 (next (addN t h)))) (hit n k))))) (
    leN (size s) k)))))))
.

Definition ClimbLaw : Prop :=
  allN (fun k => allN (fun j => given (leN 2 k) (
    allS (fun s => given (allN (fun n => given (belongs n s) (both (ltN n (pow2 (height k j))) (hit n k)))) (
    leN (size s) (bill k j))))))
.

Definition CostLaw : Prop :=
  allN (fun k => allN (fun m => given (leN 2 k) (
    allS (fun s => given (through k m s) (
    leN (size s) (bill k (next (lg (lg m)))))))))
.

Definition NearbyLaw : Prop :=
  allN (fun a => allN (fun d => allN (fun b =>
    given (ltN a 64) (given (leN d (level a)) (given (leN d 6) (
    series b d 64 a))))))
.

Definition ProfileLaw : Prop :=
  same popList (put 64 (put 48 (put 32 (put 24 (put 20 (put 18 (put 17 ns)))))))
.

Definition CeilingLaw : Prop :=
  allN (fun b => allN (fun d => allN (fun c =>
    iffP (atMost b d c) (leN (pop (minN d 6)) c))))
.

Definition FirstDepthLaw : Prop :=
  allN (fun b => allN (fun d =>
    iffP (atMost b d 18) (leN 5 d)))
.

Definition LossLaw : Prop :=
  allN (fun b => allN (fun d => given (leN 6 d) (
    both (atMost b d 17) (deny (atMost b d 16)))))
.

Definition LateLaw : Prop :=
  allN (fun a => allN (fun d => allN (fun b =>
    given (ltN a 64) (given (leN 6 (level a)) (
    series b d 64 a)))))
.

Definition ByteListLaw : Prop :=
  both unique (both (eqN lengthN 18) (deny (listed 101)))
.

Definition ByteDepthLaw : Prop :=
  allN (fun d => allN (fun b =>
    iffP (inside b d) (leN 8 d)))
.

Definition ReturnLaw : Prop :=
  allN (fun a => allN (fun d => allN (fun b =>
    given (listed a) (
    series b d 256 a))))
.

Definition ExtraLaw : Prop :=
  allN (fun b =>
    series b 7 256 101)
.

Definition PairLaw : Prop :=
  both (listed 37) (listed 165)
.

Definition TwinsLaw : Prop :=
  allN (fun x => allN (fun y => given (listed x) (
    given (listed y) (given (ltN x y) (given (eqN (remN x 64) (remN y 64)) (
    both (eqN x 37) (eqN y 165)))))))
.

Definition NecessaryLaw : Prop :=
  allN (fun n => given (hit n 18) (
    listed (remN n 256)))
.

Theorem event_law : EventLaw.
Proof.
  intros k n. split; exact (fun h => h).
Qed.

Theorem threshold_law : ThresholdLaw.
Proof.
  exact Bands.sparse_iff.
Qed.

Theorem blocks_law : BlocksLaw.
Proof.
  exact Bands.blocks.
Qed.

Theorem words_law : WordsLaw.
Proof.
  intros k w K s N. exact (Survivors.cap k w s K N).
Qed.

Theorem band_law : BandLaw.
Proof.
  intros k t h K W s N. exact (Bands.band k t h s K W N).
Qed.

Theorem climb_law : ClimbLaw.
Proof.
  exact Bands.envelope.
Qed.

Theorem cost_law : CostLaw.
Proof.
  intros k m K s N H. exact (Bands.universal k m s K N H).
Qed.

Theorem nearby_law : NearbyLaw.
Proof.
  exact Reach.late.
Qed.

Theorem profile_law : ProfileLaw.
Proof.
  exact Reach.counts.
Qed.

Theorem ceiling_law : CeilingLaw.
Proof.
  exact Forever.exact_any.
Qed.

Theorem first_depth_law : FirstDepthLaw.
Proof.
  exact Reach.threshold.
Qed.

Theorem loss_law : LossLaw.
Proof.
  exact Forever.loss.
Qed.

Theorem late_law : LateLaw.
Proof.
  exact Forever.forever.
Qed.

Theorem byte_list_law : ByteListLaw.
Proof.
  exact ByteWords.different.
Qed.

Theorem byte_depth_law : ByteDepthLaw.
Proof.
  exact ByteWords.all_in.
Qed.

Theorem return_law : ReturnLaw.
Proof.
  exact Forever.attainable.
Qed.

Theorem extra_law : ExtraLaw.
Proof.
  exact ByteWords.rejected.
Qed.

Theorem pair_law : PairLaw.
Proof.
  exact Forever.pair.
Qed.

Theorem twins_law : TwinsLaw.
Proof.
  exact ByteWords.twins.
Qed.

Theorem necessary_law : NecessaryLaw.
Proof.
  exact ByteWords.hit.
Qed.
