From Stdlib Require Import Arith List Lia Permutation.
Require Import Meter Orbit SharedLift Windows MissingTick Clock.
Definition allN(p:nat->Prop):=forall i,p i.
Definition allL(p:list nat->Prop):=forall t,p t.
Definition allM(p:Menu->Prop):=forall m,p m.
Definition allR(p:Schedules->Prop):=forall m,p m.
Definition both(a b:Prop):=a /\ b.
Definition implies(a b:Prop):=a->b.
Definition iffP(a b:Prop):=a<->b.
Definition eqN(a b:nat):=a=b.
Definition leN(a b:nat):=a<=b.
Definition ltN(a b:nat):=a<b.
Definition positive(a:nat):=0<a.
Definition nilTicks:list nat:=nil.
Definition keep(a b:list nat):=a=b.
Definition unordered(a b:list nat):=Permutation a b.
Definition quotient:=Nat.div.
Definition lesser:=Nat.min.
Definition codes(b:nat):=2^b.
Definition still:=CanDecode.
Definition identifies:=Identifies.
Definition phases:=Phases.
Definition full:=Full.
Definition carry:=Portable.
Definition remainder:=Nat.modulo.
Definition earlier (a b:nat):=a<b.
Definition tapeEq n s i j:=tape n s i=tape n s j.
Definition found(o:option nat)x:=o=Some x.
Definition trace:=record.
Definition holds:=offered.
Definition blindSum:=blindRead(fun i=>i mod 8).

Definition LabelsLaw : Prop :=
allN (fun n => allN (fun g => allN (fun k =>
  implies (positive g)
  (iffP (still n g k) (leN (lesser n g) k)))))
.
Definition MeterLaw : Prop :=
allN (fun n => allN (fun g => allN (fun b =>
  implies (positive g)
  (iffP (still n g (codes b)) (leN (lesser n g) (codes b))))))
.
Definition ShadowLaw : Prop :=
allN (fun n => allL (fun ts =>
  iffP (identifies n ts) (phases n ts)))
.
Definition StrideLaw : Prop :=
allN (fun n => allN (fun s =>
  implies (positive n)
  (iffP (full n s) (eqN (width n s) 1))))
.
Definition CycleLaw : Prop :=
allN (fun n => allN (fun s => allN (fun i => allN (fun j =>
  implies (positive n)
  (iffP (tapeEq n s i j) (eqN (quotient i (width n s)) (quotient j (width n s))))))))
.
Definition ShuffleLaw : Prop :=
allN (fun n => allN (fun s => allN (fun i => allL (fun xs =>
  implies (positive n)
  (implies (unordered xs (tape n s i))
  (eqN (unpack n s xs) (quotient i (width n s))))))))
.
Definition AdvanceLaw : Prop :=
allN (fun n => allN (fun k => allM (fun menu =>
  implies (positive n)
  (implies (live menu)
  (iffP (carry n k menu) (bound n k menu))))))
.
Definition PairLaw : Prop :=
allN (fun k =>
  iffP (carry 12 k pair) (leN 4 k))
.
Definition StrictLaw : Prop :=
allN (fun n => allL (fun ts => allN (fun i => allN (fun j =>
  implies (leN i j)
  (implies (ltN j n)
  (implies (separates n i j ts)
  (earlier (score n ts i) (score n ts j))))))))
.
Definition ScheduleLaw : Prop :=
allN (fun n => allN (fun k => allR (fun routes =>
  implies (positive k)
  (iffP (holds n k routes) (windows n k routes)))))
.
Definition ReadLaw : Prop :=
allN (fun n => allN (fun k => allR (fun routes =>
  implies (positive k)
  (implies (windows n k routes)
  (readable n k routes)))))
.
Definition HitsLaw : Prop :=
allN (fun n => allN (fun k => allN (fun e => allL (fun ts =>
  iffP (windows n k (lostMenu ts e)) (robust n k e ts)))))
.
Definition LossLaw : Prop :=
allN (fun n => allN (fun k => allN (fun e => allL (fun ts =>
  implies (positive k)
  (iffP (holds n k (lostMenu ts e)) (robust n k e ts))))))
.
Definition FindLaw : Prop :=
allN (fun n => allN (fun k => allN (fun e => allL (fun ts => allL (fun xs => allN (fun i =>
  implies (robust n k e ts)
  (implies (positive k)
  (implies (lostMenu ts e xs)
  (implies (ltN i n)
  (allL (fun ys =>
  implies (unordered ys (trace n xs i))
  (found (locate n k xs ys (remainder i k)) i))))))))))))
.
Definition TwiceLaw : Prop :=
robust 12 4 1 ticks
.
Definition VeilLaw : Prop :=
allN (fun i =>
  implies (ltN i 8)
  (both (lostMenu ticks 1 (remaining i)) (keep (trace 12 (remaining i) i) shared)))
.
Definition PostedLaw : Prop :=
allN (fun k =>
  iffP (posted k) (leN 4 k))
.
Definition BlindLaw : Prop :=
blindSum
.
Definition HiddenLaw : Prop :=
allN (fun k =>
  iffP (hidden k) (leN 8 k))
.

Theorem labels_law : LabelsLaw.
Proof. exact Meter.labels_iff. Qed.
Theorem meter_law : MeterLaw.
Proof. exact Meter.bits_iff. Qed.
Theorem shadow_law : ShadowLaw.
Proof. exact Meter.schedule_iff. Qed.
Theorem stride_law : StrideLaw.
Proof. exact Orbit.full_iff. Qed.
Theorem cycle_law : CycleLaw.
Proof. exact Orbit.oneCycle. Qed.
Theorem shuffle_law : ShuffleLaw.
Proof. exact Orbit.shuffled. Qed.
Theorem advance_law : AdvanceLaw.
Proof. exact SharedLift.minimum. Qed.
Theorem pair_law : PairLaw.
Proof. exact SharedLift.exampleCost. Qed.
Theorem strict_law : StrictLaw.
Proof. exact Windows.strict. Qed.
Theorem schedule_law : ScheduleLaw.
Proof. exact Windows.windowPrice. Qed.
Theorem read_law : ReadLaw.
Proof. exact Windows.usable. Qed.
Theorem hits_law : HitsLaw.
Proof. exact MissingTick.after. Qed.
Theorem loss_law : LossLaw.
Proof. exact MissingTick.erasures. Qed.
Theorem find_law : FindLaw.
Proof. exact MissingTick.restored. Qed.
Theorem twice_law : TwiceLaw.
Proof. exact Clock.resilient. Qed.
Theorem veil_law : VeilLaw.
Proof. exact Clock.veil. Qed.
Theorem posted_law : PostedLaw.
Proof. exact Clock.postedPrice. Qed.
Theorem blind_law : BlindLaw.
Proof. exact Clock.blind. Qed.
Theorem hidden_law : HiddenLaw.
Proof. exact Clock.hiddenPrice. Qed.
