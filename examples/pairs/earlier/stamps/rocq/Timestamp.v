From Stdlib Require Import Arith Lia.
Require Import StrictOrder RankBand FixedLinks ClockOrder OneTime BlockOrder.

Definition allN(p:nat->Prop):=forall n,p n.
Definition allO n(p:Order n->Prop):=forall t,p t.
Definition allC n(p:Clock n->Prop):=forall t,p t.
Definition allF(p:Link->Prop):=forall f,p f.
Definition allH {n}(a b:Order n)(p:before a b->Prop):=forall h,p h.
Definition someF(p:Link->Prop):=exists f,p f.
Definition someN(p:nat->Prop):=exists x,p x.
Definition implies(a b:Prop):=a->b.
Definition both(a b:Prop):=a /\ b.
Definition either(a b:Prop):=a \/ b.
Definition deny(a:Prop):=~a.
Definition iffP(a b:Prop):=a<->b.
Definition eqN(a b:nat):=a=b.
Definition leN(a b:nat):=a<=b.
Definition ltN(a b:nat):=a<b.
Definition addN:=Nat.add.
Definition next:=S.

Definition StrictLaw : Prop :=
allN (fun n => allO n (fun t => allN (fun k =>
  iffP (Possible t k) (Fits t k))))
.
Definition PointLaw : Prop :=
allN (fun n => allO n (fun t => allN (fun k =>
  iffP (Fits t k) (band t t k))))
.
Definition ShiftLaw : Prop :=
allN (fun n => allN (fun k =>
  implies (leN k n)
  (Matching n (shift n k))))
.
Definition ScoreLaw : Prop :=
allN (fun n => allO n (fun t => allN (fun k =>
  implies (Fits t k)
  (both (Matching n (shift n k)) (eqN (score t (shift n k)) k)))))
.
Definition MixLaw : Prop :=
allN (fun n => allO n (fun a => allO n (fun b => allH a b (fun _h => allN (fun k =>
  inside a b (mix a b _h k))))))
.
Definition ConstructLaw : Prop :=
allN (fun n => allO n (fun a => allO n (fun b => allN (fun k => allH a b (fun _h =>
  implies (band a b k)
  (both (inside a b (mix a b _h k))
    (both (Matching n (shift n k))
     (both (eqN (score (mix a b _h k) (shift n k)) k)
      (allN (fun i => implies (ltN i n) (iffP (leN (rank (mix a b _h k) i) (shift n k i)) (ltN i k))))))))))))
.
Definition BandLaw : Prop :=
allN (fun n => allO n (fun a => allO n (fun b => allH a b (fun _h => allN (fun k =>
  iffP (allowed a b k) (band a b k))))))
.
Definition EndpointsLaw : Prop :=
allN (fun n => allO n (fun a => allO n (fun b => allH a b (fun _h => allN (fun k =>
  iffP (allowed a b k)
    (both (someN (fun x => both (Possible b x) (leN x k)))
      (someN (fun y => both (Possible a y) (leN k y)))))))))
.
Definition MiddleLaw : Prop :=
allN (fun n => allO n (fun a => allO n (fun b => allN (fun x => allN (fun y => allN (fun k => allH a b (fun _h =>
  implies (allowed a b x)
  (implies (allowed a b y)
  (implies (leN x k)
  (implies (leN k y)
  (allowed a b k)))))))))))
.
Definition MonotoneLaw : Prop :=
allN (fun n => allO n (fun a => allO n (fun b => allF (fun f => allH a b (fun _h =>
  leN (score b f) (score a f))))))
.
Definition FixedLaw : Prop :=
allN (fun n => allO n (fun a => allO n (fun b => allH a b (fun _h => allF (fun f => allN (fun k =>
  iffP (fixed a b f k) (both (leN (score b f) k) (leN k (score a f)))))))))
.
Definition StepLaw : Prop :=
allN (fun n => allO n (fun a => allO n (fun b => allH a b (fun _h => allF (fun f => allN (fun i =>
  implies (ltN i n)
  (eqN (score (mix a b _h (next i)) f) (addN (score (mix a b _h i) f) (change a b f i)))))))))
.
Definition ToggleLaw : Prop :=
allN (fun n => allO n (fun a => allO n (fun b => allN (fun i => allH a b (fun _h =>
  implies (ltN i n)
  (implies (ltN (rank a i) (rank b i))
  (someF (fun f => both (Matching n f)
    (eqN (score (mix a b _h (next i)) f) (addN (score (mix a b _h i) f) 1))))))))))
.
Definition RigidLaw : Prop :=
allN (fun n => allO n (fun a => allO n (fun b => allH a b (fun _h =>
  iffP (stable a b) (allN (fun i => implies (ltN i n) (eqN (rank a i) (rank b i))))))))
.
Definition RefineLaw : Prop :=
allN (fun n => allC n (fun p => allC n (fun e => allO n (fun r =>
  iffP (refines p e r) (inside (endpoint p e 0) (endpoint p e 1) r)))))
.
Definition ClockLaw : Prop :=
allN (fun n => allC n (fun p => allC n (fun e => allN (fun k =>
  iffP (attainable p e k) (band (endpoint p e 0) (endpoint p e 1) k)))))
.
Definition LinkedLaw : Prop :=
allN (fun n => allC n (fun p => allC n (fun e => allF (fun f =>
  implies (Matching n f)
  (eqN (score (endpoint p e 0) f) (addN (score (endpoint p e 1) f) (ties p e f)))))))
.
Definition ClearLaw : Prop :=
allN (fun n => allC n (fun p => allC n (fun e =>
  iffP (stable (endpoint p e 0) (endpoint p e 1)) (clear p e))))
.
Definition FreeLaw : Prop :=
allN (fun n => allN (fun k =>
  iffP (freely n k) (leN k n)))
.
Definition BlocksLaw : Prop :=
allN (fun n => allN (fun k =>
  iffP (blockwise n k) (either (eqN k n) (eqN k 0))))
.
Definition ControlLaw : Prop :=
both (freely 2 1) (deny (blockwise 2 1))
.
Definition SubsetLaw : Prop :=
allN (fun n => allC n (fun p => allC n (fun e => allN (fun k =>
  implies (atomic p e k)
  (attainable p e k)))))
.
Definition PolicyLaw : Prop :=
allN (fun n => allC n (fun p => allC n (fun e => allN (fun k =>
  implies (attainable p e k)
  (implies (deny (conflict p e k))
  (Possible (grouped p e (choose p e k)) k))))))
.
Definition LostLaw : Prop :=
allN (fun n => allC n (fun p => allC n (fun e => allN (fun k =>
  iffP (missing p e k) (conflict p e k)))))
.
Definition OversizeLaw : Prop :=
allN (fun n => allC n (fun p => allC n (fun e =>
  iffP (someN (fun c => missing p e c)) (large p e))))
.

Theorem strict_law : StrictLaw.
Proof. exact StrictOrder.possible_iff. Qed.
Theorem point_law : PointLaw.
Proof. exact StrictOrder.pointwise. Qed.
Theorem shift_law : ShiftLaw.
Proof. exact StrictOrder.shift_matching. Qed.
Theorem score_law : ScoreLaw.
Proof. exact StrictOrder.sufficient. Qed.
Theorem mix_law : MixLaw.
Proof. exact RankBand.between. Qed.
Theorem construct_law : ConstructLaw.
Proof. exact RankBand.build. Qed.
Theorem band_law : BandLaw.
Proof. exact RankBand.criterion. Qed.
Theorem endpoints_law : EndpointsLaw.
Proof. exact RankBand.endpoints. Qed.
Theorem middle_law : MiddleLaw.
Proof. exact RankBand.interval. Qed.
Theorem monotone_law : MonotoneLaw.
Proof. exact RankBand.monotone. Qed.
Theorem fixed_law : FixedLaw.
Proof. exact FixedLinks.rangeFixed. Qed.
Theorem step_law : StepLaw.
Proof. exact FixedLinks.increment. Qed.
Theorem toggle_law : ToggleLaw.
Proof. exact FixedLinks.toggle. Qed.
Theorem rigid_law : RigidLaw.
Proof. exact FixedLinks.rigid. Qed.
Theorem refine_law : RefineLaw.
Proof. exact ClockOrder.bridge. Qed.
Theorem clock_law : ClockLaw.
Proof. exact ClockOrder.clockRange. Qed.
Theorem linked_law : LinkedLaw.
Proof. exact ClockOrder.difference. Qed.
Theorem clear_law : ClearLaw.
Proof. exact ClockOrder.exactly. Qed.
Theorem free_law : FreeLaw.
Proof. exact OneTime.bucket. Qed.
Theorem blocks_law : BlocksLaw.
Proof. exact OneTime.blocks. Qed.
Theorem control_law : ControlLaw.
Proof. exact OneTime.test. Qed.
Theorem subset_law : SubsetLaw.
Proof. exact BlockOrder.permits. Qed.
Theorem policy_law : PolicyLaw.
Proof. exact BlockOrder.noGap. Qed.
Theorem lost_law : LostLaw.
Proof. exact BlockOrder.lost. Qed.
Theorem oversize_law : OversizeLaw.
Proof. exact BlockOrder.size. Qed.
