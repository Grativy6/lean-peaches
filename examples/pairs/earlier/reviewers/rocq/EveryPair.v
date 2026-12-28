From Stdlib Require Import Arith Bool.
Require Import SameB Triangle Normalize Crossings Shapes Price Receipts Even Original.
Definition allN (p:nat->Prop):=forall n,p n.
Definition allB (p:bool->Prop):=forall b,p b.
Definition allF (p:Bits->Prop):=forall w,p w.
Definition allS (p:Stock->Prop):=forall s,p s.
Definition allR (p:Report->Prop):=forall r,p r.
Definition allD (p:(nat->nat)->Prop):=forall d,p d.
Definition eqB (x y:bool):=x=y.
Definition adjust:=Normalize.alter.
Definition rev:=negb.
Definition original n s j x :=
 exists w,Walk n true s w /\ w j=x /\ w (S j)=x.
Definition forced n s j u :=
 forall w,Walk n true s w -> forall i,i<=n -> w i=jump j u i.

Definition FusionLaw : Prop :=
everyCode (fun nextName => everyN (fun a =>
  everyN (fun e => everyN (fun x => everyN (fun f => everyN (fun y => everyN (fun c =>
    everyN (fun d => everyN (fun z =>
      iffP (Fuse nextName a e x (Pack f y) y c d z)
           (both (Chain nextName a e x f y c) (SameB e x d z)))))))))))
.
Definition ObstructionLaw : Prop :=
everyRel Bit (fun p => everyRel Bit (fun q => everyRel Bit (fun r =>
  iffP (both (Local Bit p q r) (denied (Fits Bit p q r))) (Odd p q r))))
.
Definition TriangleLaw : Prop :=
allR (fun p => allR (fun q => allR (fun r =>
  iffP (failure p q r) (priced p q r))))
.
Definition OfferLaw : Prop :=
allN (fun a => allB (fun x => allN (fun b => allB (fun y =>
  iffP (stitches a x b y) (both (eqN a b) (eqB x y))))))
.
Definition ClosedLaw : Prop :=
allN (fun n => allF (fun g => allS (fun s => allD (fun d => allF (fun w => allF (fun z =>
  iffP (checked n g s d w z) (joined n g s d w z)))))))
.
Definition WitnessLaw : Prop :=
allN (fun n => allF (fun g => allS (fun s =>
  iffP (witnessed n g s) (Supports n g s))))
.
Definition TransformLaw : Prop :=
allN (fun n => allF (fun g => allS (fun s => allF (fun w =>
  iffP (Draw n g s w) (Walk n (prefixBit g n) (labels g s) (adjust g w))))))
.
Definition SupportLaw : Prop :=
allN (fun n => allF (fun g => allS (fun s =>
  iffP (Supports n g s) (full n (prefixBit g n) (labels g s)))))
.
Definition StartLaw : Prop :=
allN (fun n => allS (fun s =>
  iffP (seated n s) (oneOrMore n s)))
.
Definition OldLaw : Prop :=
allN (fun n => allS (fun s => allN (fun i => allB (fun x =>
  implies (ltN i n)
  (iffP (original n s i x) (covers n s i x))))))
.
Definition OnlyLaw : Prop :=
allN (fun n => allS (fun s => allN (fun j => allB (fun u =>
  implies (singleOnly n s j u)
  (both (seated n s)
    (both (forced n s j u)
    (denied (full n true s))))))))
.
Definition TwoLaw : Prop :=
allN (fun n => allS (fun s =>
  iffP (full n true s) (bothWays n s)))
.
Definition ShapeLaw : Prop :=
allN (fun n => allS (fun s =>
  implies (ltN 0 n)
  (iffP (full n true s) (either (trio n s) (box n s)))))
.
Definition RawLaw : Prop :=
allN (fun n => allF (fun g => allS (fun s =>
  implies (ltN 0 n)
  (implies (eqB (prefixBit g n) true)
  (iffP (witnessed n g s) (either (trio n (labels g s)) (box n (labels g s))))))))
.
Definition TransferLaw : Prop :=
allN (fun n => allF (fun g => allS (fun s => allN (fun k =>
  implies (eqB (prefixBit g n) true)
  (iffP (repairable n g s k) (normalized n (labels g s) k))))))
.
Definition PriceLaw : Prop :=
allN (fun n => allF (fun g =>
  implies (ltN 0 n)
  (implies (eqB (prefixBit g n) true)
  (allS (fun s => allN (fun k =>
  iffP (repairable n g s k) (either (both (trio n (labels g s)) (leN 3 k)) (both (box n (labels g s)) (leN 4 k)))))))))
.
Definition ThreeLaw : Prop :=
allN (fun n => allF (fun g => allN (fun k =>
  implies (leN 3 n)
  (implies (eqB (prefixBit g n) true)
  (iffP (repairable n g allOpen k) (leN 3 k))))))
.
Definition PairLaw : Prop :=
allN (fun n => allS (fun s =>
  iffP (full n false s) (partner n s)))
.
Definition EvenLaw : Prop :=
allN (fun n => allF (fun g => allS (fun s =>
  implies (eqB (prefixBit g n) false)
  (iffP (witnessed n g s) (partner n (labels g s))))))
.
Definition ZeroLaw : Prop :=
allN (fun n => allF (fun g => allS (fun s => allN (fun k =>
  implies (eqB (prefixBit g n) false)
  (repairable n g s k)))))
.

Theorem fusion_law : FusionLaw.
Proof. exact SameB.fusion_law. Qed.
Theorem obstruction_law : ObstructionLaw.
Proof. exact Triangle.obstruction_law. Qed.
Theorem triangle_law : TriangleLaw.
Proof. exact Original.triangle_price. Qed.
Theorem offer_law : OfferLaw.
Proof. exact Receipts.link. Qed.
Theorem closed_law : ClosedLaw.
Proof. exact Receipts.chain_iff. Qed.
Theorem witness_law : WitnessLaw.
Proof. exact Receipts.witness_iff. Qed.
Theorem transform_law : TransformLaw.
Proof. exact Normalize.switch. Qed.
Theorem support_law : SupportLaw.
Proof. exact Normalize.recode. Qed.
Theorem start_law : StartLaw.
Proof. exact Crossings.start_iff. Qed.
Theorem old_law : OldLaw.
Proof. exact Crossings.old_iff. Qed.
Theorem only_law : OnlyLaw.
Proof. exact Original.rigid. Qed.
Theorem two_law : TwoLaw.
Proof. exact Crossings.full_iff. Qed.
Theorem shape_law : ShapeLaw.
Proof. exact Shapes.complete_iff. Qed.
Theorem raw_law : RawLaw.
Proof. exact Receipts.obstruction. Qed.
Theorem transfer_law : TransferLaw.
Proof. exact Price.carried. Qed.
Theorem price_law : PriceLaw.
Proof. exact Price.price. Qed.
Theorem three_law : ThreeLaw.
Proof. exact Receipts.three. Qed.
Theorem pair_law : PairLaw.
Proof. exact Even.even_iff. Qed.
Theorem even_law : EvenLaw.
Proof. exact Even.preserved. Qed.
Theorem zero_law : ZeroLaw.
Proof. exact Even.no_cost. Qed.
