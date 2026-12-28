From Stdlib Require Import Arith Bool ZArith Lia List.
Import ListNotations.
Require Import SunflowerGaps OneBend BentTrial GentleTurn Clearance ThreeCorners FiveCorners SevenGate PivotBound MovingJoint.

Definition Family := Zed -> Zed -> Prop.
Definition allFamilies (p:Family -> Prop) := forall w,p w.
Definition aN : Zed := 339366%Z.
Definition bN : Zed := 451%Z.
Definition aK : Zed := 189012%Z.
Definition bK : Zed := 1623%Z.
Definition s55 : Zed := 55%Z.
Definition s56 : Zed := 56%Z.
Definition c894 : Zed := 894%Z.
Definition c3246 : Zed := 3246%Z.
Definition c8 : Zed := 8%Z.

Definition Diff : Zed -> Zed -> Zed -> Zed -> Zed :=
fun d e a b => subZ (mulZ d b) (mulZ a e)
.

Definition Change : Zed -> Zed -> Zed -> Zed -> Zed :=
fun d e a b => subZ (mulZ (Rise a b) (Run d e)) (mulZ (Rise d e) (Run a b))
.

Definition CoverRate : Zed -> Zed -> Zed -> Zed -> Zed -> Prop :=
fun d e a b h => ltZ (mulZ (mulZ d a) (mulZ h (Change d e a b)))
   (mulZ (Diff d e a b) (mulZ (Run d e) (Run a b)))
.

Definition BeatRate : Zed -> Zed -> Zed -> Zed -> Zed -> Prop :=
fun d e a b h => ltZ (mulZ (Diff d e a b) (mulZ (Run d e) (Run a b)))
   (mulZ (mulZ d a) (mulZ h (Change d e a b)))
.

Definition AtMost : Zed -> Zed -> Zed -> Zed -> Prop :=
fun d e n k => leZ (mulZ n (Run d e)) (mulZ k (Rise d e))
.

Definition Meets : Spot -> Spot -> Spot -> Zed -> Zed -> Prop :=
fun c a b n k => leZ (mulZ n (Product c a b)) (mulZ k (mag (Area c a b)))
.

Definition Offered : Zed -> Zed -> Mask -> Zed -> Zed -> Prop :=
fun d e m n k => someP (fun c => someP (fun a => someP (fun b => both
    (AtWidthRatio d e c a b m) (Meets c a b n k))))
.

Definition AnySeven : Zed -> Zed -> Zed -> Zed -> Prop :=
fun d e n k => someM (fun m => Offered d e m n k)
.

Definition Valid : Family -> Prop :=
fun w => both (someZ (fun d => someZ (fun e => w d e)))
  (allZ (fun d => allZ (fun e => imp (w d e) (Domain d e))))
.

Definition Frontier : Family -> Zed -> Zed -> Prop :=
fun w n k => allZ (fun d => allZ (fun e => imp (w d e) (AtMost d e n k)))
.

Definition Possible : Family -> Zed -> Zed -> Prop :=
fun w n k => allZ (fun d => allZ (fun e => imp (w d e) (AnySeven d e n k)))
.

Definition Together : Family -> Mask -> Zed -> Zed -> Prop :=
fun w m n k => allZ (fun d => allZ (fun e => imp (w d e) (Offered d e m n k)))
.

Definition BestSet : Family -> Mask -> Prop :=
fun w m => allZ (fun n => allZ (fun k => imp (ltZ zz k)
    (imp (Possible w n k) (Together w m n k))))
.

Definition FormulaLaw : Prop :=
allZ (fun d => allZ (fun e =>
  both (eqZ (Rise d e) (subZ (addZ (mulZ aN (mulZ d d)) (mulZ bN (mulZ e d))) (double (mulZ e e))))
       (eqZ (Run d e) (subZ (mulZ aK (mulZ d d)) (mulZ bK (mulZ e d))))))
.

Definition SecantLaw : Prop :=
allZ (fun d => allZ (fun e => allZ (fun a => allZ (fun b =>
  imp (Domain d e) (imp (Domain a b) (imp (ltZ zz (Diff d e a b))
   (both (CoverRate d e a b s55) (BeatRate d e a b s56))))))))
.

Definition RescaleLaw : Prop :=
allZ (fun d => allZ (fun e => allN (fun j => allN (fun k =>
  imp (Aligned d e j k) (both
    (eqZ (mulZ (mulZ (castZ j) (castZ j)) (Rise d e)) (mulZ (mulZ d d) (Rise (castZ j) (castZ k))))
    (eqZ (mulZ (mulZ (castZ j) (castZ j)) (Run d e)) (mulZ (mulZ d d) (Run (castZ j) (castZ k)))))))))
.

Definition PriceLaw : Prop :=
allZ (fun d => allZ (fun e => allP (fun c => allP (fun a => allP (fun b => allM (fun m =>
  imp (Domain d e) (imp (AtWidthRatio d e c a b m) (both
     (ltZ zz (Product c a b)) (InsideCurve d e c a b)))))))))
.

Definition OptimumLaw : Prop :=
allZ (fun d => allZ (fun e =>
  imp (Domain d e) (both (AtWidthRatio d e (Hinge d e) (Gold d e) (Blue d e) (inMask chosen))
    (OnCurve d e (Hinge d e) (Gold d e) (Blue d e)))))
.

Definition OnlyLaw : Prop :=
allZ (fun d => allZ (fun e => allP (fun c => allP (fun a => allP (fun b => allM (fun m =>
  imp (Domain d e) (imp (AtWidthRatio d e c a b m)
    (imp (OnCurve d e c a b) (Rows m)))))))))
.

Definition TestLaw : Prop :=
allZ (fun d => allZ (fun e => allZ (fun n => allZ (fun k =>
  imp (Domain d e) (imp (ltZ zz k)
   (both (iffP (AnySeven d e n k) (AtMost d e n k))
     (iffP (Offered d e (inMask chosen) n k) (AtMost d e n k))))))))
.

Definition EnvelopeLaw : Prop :=
allFamilies (fun w => allZ (fun n => allZ (fun k =>
  imp (Valid w) (imp (ltZ zz k) (both (iffP (Possible w n k) (Frontier w n k))
     (iffP (Together w (inMask chosen) n k) (Frontier w n k)))))))
.

Definition SameSevenLaw : Prop :=
allFamilies (fun w => imp (Valid w) (both (BestSet w (inMask chosen))
    (allM (fun m => imp (BestSet w m) (Rows m)))))
.

Definition MarginLaw : Prop :=
allZ (fun d => allZ (fun m =>
  imp (ltZ zz d) (imp (leZ zz m)
   (both (iffP (Domain d (subZ d (double m))) (leZ (mulZ base m) (mulZ gain d)))
    (both (eqZ (Rise d (subZ d (double m)))
      (subZ (subZ (mulZ kappa (mulZ d d)) (mulZ c894 (mulZ m d))) (mulZ c8 (mulZ m m))))
     (eqZ (Run d (subZ d (double m))) (addZ (mulZ rho (mulZ d d)) (mulZ c3246 (mulZ m d)))))))))
.

Definition MonotoneLaw : Prop :=
allZ (fun d => allZ (fun e => allZ (fun a => allZ (fun b =>
  imp (Domain d e) (imp (Domain a b) (imp (leZ zz (Diff d e a b))
     (AtMost a b (Rise d e) (Run d e))))))))
.

Definition BracketLaw : Prop :=
allFamilies (fun w => allZ (fun d => allZ (fun e => allZ (fun a => allZ (fun b =>
  imp (Valid w) (imp (Domain d e) (imp (w a b)
     (imp (allZ (fun j => allZ (fun k => imp (w j k) (leZ zz (Diff d e j k)))))
       (both (Together w (inMask chosen) (Rise d e) (Run d e))
        (allZ (fun n => allZ (fun k => imp (ltZ zz k) (imp (Possible w n k) (AtMost a b n k))))))))))))))
.

Theorem formula_law : FormulaLaw.
Proof.
  intros d e. unfold both,eqZ,Run,Rise,XA,YA,XB,YB,xA0,yA0,xB0,yB0,aN,bN,aK,bK,addZ,subZ,mulZ,double.
  split;nia.
Qed.

Definition factor (d e a b:Z) := (636035430*d*a-378024*(d*b+e*a)+3246*e*b)%Z.

Lemma sandwich (d e a b:Z) (u:Domain d e) (v:Domain a b) :
    (55*factor d e a b < (189012*d-1623*e)*(189012*a-1623*b) /\
    (189012*d-1623*e)*(189012*a-1623*b) < 56*factor d e a b)%Z.
Proof.
  unfold Domain,both,ltZ,leZ,zz,minQ,normQ,mulZ in u,v.
  pose proof (Z.mul_pos_pos (2*e-d) (2*b-a) ltac:(lia) ltac:(lia)).
  pose proof (Z.mul_nonneg_nonneg (2*e-d) (a-b) ltac:(lia) ltac:(lia)).
  pose proof (Z.mul_nonneg_nonneg (d-e) (2*b-a) ltac:(lia) ltac:(lia)).
  pose proof (Z.mul_nonneg_nonneg (d-e) (a-b) ltac:(lia) ltac:(lia)).
  unfold factor. split;nia.
Qed.

Theorem secant_law : SecantLaw.
Proof.
  intros d e a b h k diff.
  assert (eq1:Change d e a b = (Diff d e a b*factor d e a b)%Z).
  { unfold Change,Diff,Run,Rise,XA,YA,XB,YB,xA0,yA0,xB0,yB0,addZ,subZ,mulZ,factor. nia. }
  assert (eq2:(Run d e * Run a b = d*a*((189012*d-1623*e)*(189012*a-1623*b)))%Z).
  { unfold Run,XA,YA,XB,YB,xA0,yA0,xB0,yB0,addZ,subZ,mulZ. nia. }
  pose proof (Z.mul_pos_pos _ _ (proj1 h) (proj1 k)) as da.
  pose proof (Z.mul_pos_pos _ _ da diff) as m.
  destruct (sandwich d e a b h k) as [l r].
  pose proof (proj1 (Z.mul_lt_mono_pos_l _ _ _ m) l) as low.
  pose proof (proj1 (Z.mul_lt_mono_pos_l _ _ _ m) r) as high.
  unfold both,CoverRate,BeatRate,ltZ,mulZ,s55,s56. rewrite eq1,eq2. split;nia.
Qed.

Theorem rescale_law : RescaleLaw.
Proof.
  intros d e j k eq. unfold Aligned,eqZ,castZ,mulZ in eq.
  pose proof (f_equal (fun x=>(x*x)%Z) eq) as h.
  pose proof (f_equal (fun x=>(Z.of_nat j*d*x)%Z) eq) as t.
  cbn beta in h,t. unfold both,eqZ,Rise,Run,XA,YA,XB,YB,xA0,yA0,xB0,yB0,subZ,mulZ,addZ,castZ.
  split;nia.
Qed.

Theorem price_law : PriceLaw.
Proof.
  intros d e c a b m h [j [k [align [t n]]]].
  assert (fit:FieldFit j k c a b) by exact (ex_intro _ m (conj t n)).
  split. exact (positive_law _ _ _ _ _ fit).
  pose proof (PivotBound.bound_law _ _ _ _ _ fit) as bd.
  destruct (rescale_law _ _ _ _ align) as [l r].
  pose proof (Z.mul_pos_pos _ _ (proj1 h) (proj1 h)) as dp.
  assert (jp:(0<Z.of_nat j)%Z) by (pose proof (proj1 t) as p; unfold positive in p;lia).
  unfold eqZ,castZ,mulZ in l,r. unfold InsideCurve,leZ,castZ,mulZ in bd |- *.
  apply (proj2 (Z.mul_le_mono_pos_l _ _ _ (Z.mul_pos_pos _ _ jp jp))).
  rewrite (Z.mul_assoc _ (Run d e) _),r,(Z.mul_assoc _ (Rise d e) _),l.
  rewrite <- (Z.mul_assoc (d*d) _ _), <- (Z.mul_assoc (d*d) (Rise _ _) _).
  exact (Z.mul_le_mono_nonneg_l _ _ _ (Z.lt_le_incl _ _ dp) bd).
Qed.

Theorem optimum_law : OptimumLaw.
Proof. intros d e h. exact (conj (construction_law _ _ h) (equality_law _ _ h)). Qed.

Theorem only_law : OnlyLaw.
Proof.
  intros d e c a b m dom [j [k [s t]]] h.
  apply (unique_law _ _ _ _ _ _ t).
  destruct (rescale_law _ _ _ _ s) as [l1 l2].
  unfold OnCurve,eqZ,castZ,mulZ in h |- *. unfold eqZ,castZ,mulZ in l1,l2.
  pose proof (Z.mul_pos_pos _ _ (proj1 dom) (proj1 dom)) as dp.
  apply (Z.mul_reg_l _ _ (d*d));[exact (Z.neq_sym _ _ (Z.lt_neq _ _ dp))|].
  rewrite (Z.mul_assoc _ (Run _ _) _),<-l2,<- (Z.mul_assoc _ (Run _ _) _),h.
  rewrite (Z.mul_assoc _ (Rise _ _) _),l1. nia.
Qed.

Lemma upper (d e n k:Z) (dom:Domain d e) (hk:ltZ zz k)
    (u:AnySeven d e n k) : AtMost d e n k.
Proof.
  destruct u as [m [c [a [b [t met]]]]].
  destruct (price_law _ _ _ _ _ _ dom t) as [p r].
  pose proof (Z.mul_le_mono_nonneg_r _ _ _ (Z.lt_le_incl _ _ (proj1 (shape_law d e dom))) met).
  pose proof (Z.mul_le_mono_nonneg_l _ _ _ (Z.lt_le_incl _ _ hk) r).
  unfold AtMost,leZ,mulZ. apply (proj2 (Z.mul_le_mono_pos_r _ _ _ p)). unfold mulZ in *. nia.
Qed.

Lemma lower (d e n k:Z) (dom:Domain d e) (can:AtMost d e n k) :
    Offered d e (inMask GentleTurn.chosen) n k.
Proof.
  destruct (optimum_law _ _ dom) as [fit eq].
  exists (Hinge d e),(Gold d e),(Blue d e). split. exact fit.
  pose proof (proj1 (price_law _ _ _ _ _ _ dom fit)) as p.
  pose proof (Z.mul_le_mono_nonneg_r _ _ _ (Z.lt_le_incl _ _ p) can) as a.
  unfold OnCurve,eqZ,mulZ in eq. unfold Meets,leZ,mulZ. unfold mulZ in a.
  apply (proj2 (Z.mul_le_mono_pos_l _ _ _ (proj1 (shape_law d e dom)))).
  pose proof (f_equal (fun t=>(k*t)%Z) eq) as u. cbn beta in u. nia.
Qed.

Theorem test_law : TestLaw.
Proof.
  intros d e n k dom hk.
  split;split.
  - exact (upper _ _ _ _ dom hk).
  - intro a. exists (inMask GentleTurn.chosen). exact (lower _ _ _ _ dom a).
  - intro a. apply (upper d e n k dom hk). exists (inMask GentleTurn.chosen). exact a.
  - exact (lower _ _ _ _ dom).
Qed.

Theorem envelope_law : EnvelopeLaw.
Proof.
  intros w n k h hk. split;split;intros f d e t.
  - exact (proj1 (proj1 (test_law d e n k (proj2 h d e t) hk)) (f d e t)).
  - exact (proj2 (proj1 (test_law d e n k (proj2 h d e t) hk)) (f d e t)).
  - exact (proj1 (proj2 (test_law d e n k (proj2 h d e t) hk)) (f d e t)).
  - exact (proj2 (proj2 (test_law d e n k (proj2 h d e t) hk)) (f d e t)).
Qed.

Theorem same_seven_law : SameSevenLaw.
Proof.
  intros w valid. split.
  - intros n k hk any. destruct (envelope_law w n k valid hk) as [l r].
    exact (proj2 r (proj1 l any)).
  - intros m good.
    assert (hk:ltZ zz five) by reflexivity.
    assert (any:Possible w nine five).
    { intros d e t. pose proof (proj2 valid d e t) as h.
      apply (proj2 (proj1 (test_law _ _ nine _ h hk))).
      exact (Z.lt_le_incl _ _ (proj2 (shape_law _ _ h))). }
    destruct (proj1 valid) as [d [e u]].
    destruct (good nine five hk any d e u) as [c [a [b [[j [k [_ tr]]] near]]]].
    exact (roster_law _ _ _ _ _ _ tr near).
Qed.

Theorem margin_law : MarginLaw.
Proof.
  intros d m pos nn. unfold ltZ,zz in pos. unfold leZ,zz in nn.
  unfold Domain,both,iffP,ltZ,leZ,eqZ,minQ,normQ,base,gain,kappa,rho,
    Rise,Run,XA,YA,XB,YB,xA0,yA0,xB0,yB0,c894,c8,c3246,double,addZ,subZ,mulZ,zz.
  split. lia. split;nia.
Qed.

Theorem monotone_law : MonotoneLaw.
Proof.
  intros d e a b h v le. unfold leZ,zz in le.
  assert (eq1:Change d e a b = (Diff d e a b*factor d e a b)%Z).
  { unfold Change,Diff,Run,Rise,XA,YA,XB,YB,xA0,yA0,xB0,yB0,addZ,subZ,mulZ,factor. nia. }
  destruct (Z.eq_dec (Diff d e a b) 0) as [eq|neq].
  - rewrite eq,Z.mul_0_l in eq1. unfold Change,subZ,mulZ in eq1. unfold AtMost,leZ,mulZ. nia.
  - assert (p:(0<Diff d e a b)%Z) by lia.
    pose proof (proj2 (secant_law _ _ _ _ h v p)) as st.
    pose proof (Z.mul_pos_pos _ _ p (Z.mul_pos_pos _ _ (proj1 (shape_law _ _ h))
      (proj1 (shape_law _ _ v)))) as l.
    pose proof (Z.mul_pos_pos _ _ (proj1 h) (proj1 v)) as r.
    unfold BeatRate,ltZ,s56,mulZ in st. pose proof (Z.lt_trans _ _ _ l st) as g.
    assert (j:(0<Change d e a b)%Z).
    { apply (proj2 (Z.mul_lt_mono_pos_l _ _ _ r)). rewrite Z.mul_0_r. nia. }
    unfold Change,subZ,mulZ in j. unfold AtMost,leZ,mulZ. nia.
Qed.

Theorem bracket_law : BracketLaw.
Proof.
  intros w d e a b v h u low. split.
  - apply (proj2 (proj2 (envelope_law w (Rise d e) (Run d e) v (proj1 (shape_law d e h))))).
    intros j k f. exact (monotone_law d e j k h (proj2 v j k f) (low j k f)).
  - intros n k hk pass. exact (proj1 (proj1 (envelope_law w n k v hk)) pass a b u).
Qed.
