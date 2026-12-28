From Stdlib Require Import Arith Bool.
Require Import TwoCovers ThreeCovers Tally Sales Cost Pairs Blocks Tight Design Exclusions Audience.
Definition allB (p:bool->Prop):=forall b,p b.
Definition allF (p:Album->Prop):=forall f,p f.
Definition allP (p:Mask->Prop):=forall x,p x.
Definition leN (i j:nat):=i<=j.
Definition ltN (i j:nat):=i<j.
Definition eqN (i j:nat):=i=j.
Definition eqB (i j:bool):=i=j.
Definition deny (p:Prop):=~p.
Definition twice (h:nat):=2*h.
Definition anyAnchor e m d s f:=exists a,resilient e m d 1 s a f.

Definition PairLaw : Prop :=
allN (fun m => allN (fun s => implies (below s two)
  (allMask (fun p => allMask (fun q =>
    both (iffP (Known m s (Join p q)) (One m (Join p q)))
      (iffP (Unseen m s (Join p q)) (Zigzag m (Join p q))))))))
.
Definition SharpLaw : Prop :=
allN (fun m => allN (fun d => allN (fun s => allN (fun b =>
  implies (below zero d) (implies (below s two)
    (iffP (someWorld (fun f => both (Breaks m d s f) (Limit m d b f)))
      (both (below (plus d d) m) (atMost (plus d d) (nextN b)))))))))
.
Definition SplitLaw : Prop :=
allN (fun m => allP (fun p => allN (fun s => allN (fun a => allN (fun i =>
  eqN (plus (diff m p s a i) (Width m (matchesAt p s a i))) (Width m p))))))
.
Definition NeighborsLaw : Prop :=
allN (fun m => allP (fun p => allN (fun s => allN (fun a =>
  eqN (plus (diff m p s a a) (diff m p s a (nextN a))) (Width m (away p a))))))
.
Definition MissingLaw : Prop :=
allN (fun m => allN (fun h => allN (fun s => allN (fun a => allP (fun p =>
  implies (ltN a m)
  (implies (safe m h s a p)
  (leN (twice h) (Width m (away p a)))))))))
.
Definition ExclusionsLaw : Prop :=
allB (fun e => allN (fun m => allN (fun h => allN (fun s => allN (fun a => allP (fun p =>
  implies (ltN a m)
  (implies (eqB (p a) true)
  (iffP (persists e m h s a p) (protect e m h s a p)))))))))
.
Definition ActualLaw : Prop :=
allN (fun m => allN (fun h => allN (fun s => allN (fun a => allP (fun p =>
  implies (ltN a m)
  (implies (eqB (p a) true)
  (iffP (persists true m h s a p) (anyActual m h s p))))))))
.
Definition ProperLaw : Prop :=
allB (fun e => allN (fun m => allN (fun d => allN (fun h => allN (fun s => allN (fun a => allF (fun f =>
  iffP (resilient e m d h s a f) (allProper e m d h s a f))))))))
.
Definition CountsLaw : Prop :=
allB (fun e => allN (fun m => allN (fun d => allN (fun h => allN (fun s => allN (fun a => allF (fun f =>
  iffP (resilient e m d h s a f) (leaks e m d h s a f))))))))
.
Definition OrdinaryLaw : Prop :=
allB (fun e => allN (fun m => allN (fun d => allN (fun s =>
  implies (ltN s 2)
  (allF (fun f =>
  iffP (anyAnchor e m d s f) (Breaks m d s f)))))))
.
Definition ReturnLaw : Prop :=
allB (fun e => allN (fun m => allN (fun d => allN (fun h => allN (fun s => allN (fun a => allF (fun f => allN (fun i =>
  implies (leaks e m d h s a f)
  (implies (ltN i d)
  (leN (twice h) (Width m (group d a f i))))))))))))
.
Definition LimitsLaw : Prop :=
allB (fun e => allN (fun m => allN (fun d => allN (fun h => allN (fun s => allN (fun a => allF (fun f =>
  implies (leaks e m d h s a f)
  (both (leN (plus 1 (times d (twice h))) m)
    (allN (fun i =>
  implies (ltN i d)
  (leN (plus 1 (times d (twice h))) (plus (Width m (f i)) (twice h)))))))))))))
.
Definition PlanLaw : Prop :=
allB (fun e => allN (fun s => allN (fun h => allN (fun d => allN (fun m =>
  implies (ltN 0 h)
  (implies (ltN 0 d)
  (implies (ltN (stop h d) m)
  (leaks e m d h s 0 (photos h d)))))))))
.
Definition PhotoLaw : Prop :=
allN (fun h => allN (fun d => allN (fun i => allN (fun m =>
  implies (ltN i d)
  (implies (ltN (stop h d) m)
  (eqN (plus (Width m (photos h d i)) (twice h)) (plus (stop h d) 1)))))))
.
Definition PriceLaw : Prop :=
allB (fun e => allN (fun m => allN (fun d => allN (fun h => allN (fun s => allN (fun b =>
  implies (ltN 0 d)
  (implies (ltN 0 h)
  (iffP (feasible e m d h s b) (both (leN (plus 1 (times d (twice h))) m)
    (leN (plus 1 (times d (twice h))) (plus b (twice h))))))))))))
.
Definition DesignLaw : Prop :=
allB (fun e => allN (fun d => allN (fun h => allN (fun s => allF (fun f =>
  iffP (leaks e (size d h) d h s 0 f) (design (size d h) d h f))))))
.
Definition OwnerLaw : Prop :=
allB (fun e => allN (fun d => allN (fun h => allN (fun s => allF (fun f =>
  implies (leaks e (size d h) d h s 0 f)
  (owner (size d h) d f))))))
.
Definition TightLaw : Prop :=
allB (fun e => allN (fun d => allN (fun h => allN (fun s => allF (fun f => allN (fun i =>
  implies (leaks e (size d h) d h s 0 f)
  (implies (ltN i d)
  (both (paired (size d h) (f i))
    (eqN (plus (Width (size d h) (f i)) (twice h)) (size d h))))))))))
.
Definition ExampleLaw : Prop :=
both (persists false 7 2 0 0 sevenMask)
    (deny (persists true 7 2 0 0 sevenMask))
.

Theorem pair_law : PairLaw.
Proof. exact TwoCovers.pair_law. Qed.
Theorem sharp_law : SharpLaw.
Proof. exact ThreeCovers.sharp_law. Qed.
Theorem split_law : SplitLaw.
Proof. exact Sales.apart. Qed.
Theorem neighbors_law : NeighborsLaw.
Proof. exact Sales.two_sides. Qed.
Theorem missing_law : MissingLaw.
Proof. exact Sales.missing. Qed.
Theorem exclusions_law : ExclusionsLaw.
Proof. exact Exclusions.persists_iff. Qed.
Theorem actual_law : ActualLaw.
Proof. exact Audience.universal. Qed.
Theorem proper_law : ProperLaw.
Proof. exact Audience.all_part. Qed.
Theorem counts_law : CountsLaw.
Proof. exact Exclusions.counts. Qed.
Theorem ordinary_law : OrdinaryLaw.
Proof. exact Exclusions.ordinary. Qed.
Theorem return_law : ReturnLaw.
Proof. exact Cost.use_group. Qed.
Theorem limits_law : LimitsLaw.
Proof. exact Cost.limits. Qed.
Theorem plan_law : PlanLaw.
Proof. exact Blocks.plan. Qed.
Theorem photo_law : PhotoLaw.
Proof. exact Blocks.width_photo. Qed.
Theorem price_law : PriceLaw.
Proof. exact Exclusions.price. Qed.
Theorem design_law : DesignLaw.
Proof. exact Design.design_iff. Qed.
Theorem owner_law : OwnerLaw.
Proof. exact Design.assigned. Qed.
Theorem tight_law : TightLaw.
Proof. exact Design.photo_pairs. Qed.
Theorem example_law : ExampleLaw.
Proof. exact Audience.split_example. Qed.
