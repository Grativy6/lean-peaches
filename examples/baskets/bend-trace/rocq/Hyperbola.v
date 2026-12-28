From Stdlib Require Import Arith Bool ZArith Lia List.
Import ListNotations.
Require Import SunflowerGaps OneBend BentTrial GentleTurn Clearance ThreeCorners FiveCorners SevenGate PivotBound MovingJoint TwoMidpoints OptimalJoint.

Definition h687 : Zed := 687%Z.
Definition h204 : Zed := 204%Z.
Definition h141336 : Zed := 141336%Z.
Definition h296 : Zed := 296%Z.
Definition h1282 : Zed := 1282%Z.
Definition h809700 : Zed := 809700%Z.
Definition h876 : Zed := 876%Z.
Definition h792 : Zed := 792%Z.
Definition h290 : Zed := 290%Z.
Definition h1623 : Zed := 1623%Z.
Definition h245 : Zed := 245%Z.
Definition h274110 : Zed := 274110%Z.
Definition h198825 : Zed := 198825%Z.
Definition h131857839 : Zed := 131857839%Z.
Definition h580 : Zed := 580%Z.
Definition h163709175 : Zed := 163709175%Z.
Definition h4 : Zed := 4%Z.
Definition h2 : Zed := 2%Z.
Definition centerX : Zed := 542304780%Z.
Definition deltaH : Zed := 2918329%Z.
Definition levelH : Zed := 534938164808790960%Z.
Definition westX : Zed := (-379)%Z.
Definition blueX : Zed := 437%Z.
Definition blueY : Zed := (-539)%Z.
Definition poleX : Zed := (-891)%Z.
Definition poleY : Zed := 483%Z.

Definition Sq : Zed -> Zed :=
fun z => mulZ z z
.

Definition U : Zed -> Zed -> Zed -> Zed :=
fun t x y => addZ (double (subZ x y)) (mulZ h687 t)
.

Definition V : Zed -> Zed -> Zed -> Zed :=
fun t x y => addZ (double (addZ x y)) (mulZ h204 t)
.

Definition P : Zed -> Zed -> Zed -> Zed :=
fun t x y => subZ (subZ (mulZ h141336 t) (mulZ h296 x)) (mulZ h1282 y)
.

Definition Q : Zed -> Zed -> Zed -> Zed :=
fun t x y => addZ (subZ (mulZ h809700 t) (mulZ h876 x)) (mulZ h792 y)
.

Definition F : Zed -> Zed -> Zed -> Zed :=
fun t x y => subZ (addZ
    (subZ (subZ (mulZ h290 (Sq x)) (mulZ h1623 (mulZ x y))) (mulZ h245 (Sq y)))
    (subZ (mulZ h274110 (mulZ t y)) (mulZ h198825 (mulZ t x))))
    (mulZ h131857839 (Sq t))
.

Definition Along : Zed -> Zed -> Zed -> Zed :=
fun t x y => subZ (subZ (mulZ h580 x) (mulZ h1623 y)) (mulZ h198825 t)
.

Definition Across : Zed -> Zed -> Zed -> Zed :=
fun t _x y => addZ (mulZ deltaH y) (mulZ h163709175 t)
.

Definition Level : Zed -> Zed -> Zed -> Prop :=
fun t x y => eqZ (subZ (mulZ deltaH (Sq (Along t x y))) (Sq (Across t x y))) (mulZ levelH (Sq t))
.

Definition Curve : Zed -> Zed -> Zed -> Prop :=
fun t x y => eqZ (F t x y) zz
.

Definition ArcHere : Zed -> Zed -> Zed -> Prop :=
fun t x y => both (ltZ zz t) (both (Curve t x y) (Domain (U t x y) (P t x y)))
.

Definition MeetWidth : Zed -> Zed -> Zed -> Zed -> Zed -> Prop :=
fun d e t x y => both (Domain d e) (HingeAt d e t x y)
.

Definition EliminationLaw : Prop :=
allZ (fun t => allZ (fun x => allZ (fun y =>
  eqZ (subZ (mulZ (P t x y) (V t x y)) (mulZ (Q t x y) (U t x y))) (mulZ h4 (F t x y)))))
.

Definition SystemLaw : Prop :=
allZ (fun d => allZ (fun e => allZ (fun t => allZ (fun x => allZ (fun y =>
  iffP (Rails d e t x y) (both
   (eqZ (mulZ d (P t x y)) (mulZ e (U t x y)))
   (eqZ (mulZ d (Q t x y)) (mulZ e (V t x y)))))))))
.

Definition SignatureLaw : Prop :=
both (eqZ (addZ (Sq h1623) (mulZ h4 (mulZ h290 h245))) deltaH)
   (both (ltZ zz deltaH) (both (ltZ zz levelH) (ltZ zz (mulZ h580 deltaH))))
.

Definition NormalLaw : Prop :=
allZ (fun t => allZ (fun x => allZ (fun y =>
  iffP (Curve t x y) (Level t x y))))
.

Definition AxisLaw : Prop :=
allZ (fun t => allZ (fun x => allZ (fun y =>
  both (eqZ (subZ (mulZ deltaH (Along t x y))
    (mulZ h580 (subZ (mulZ deltaH x) (mulZ centerX t)))) (negZ (mulZ h1623 (Across t x y))))
   (eqZ (Across t x y) (addZ (mulZ deltaH y) (mulZ h163709175 t))))))
.

Definition SideLaw : Prop :=
allZ (fun d => allZ (fun e => allZ (fun t => allZ (fun x => allZ (fun y =>
  imp (ltZ zz t) (imp (MeetWidth d e t x y) (both (ltZ zz (U t x y)) (ltZ zz (Along t x y)))))))))
.

Definition ArcLaw : Prop :=
allZ (fun t => allZ (fun x => allZ (fun y =>
  iffP (Reached t x y) (ArcHere t x y))))
.

Definition InverseLaw : Prop :=
allZ (fun t => allZ (fun x => allZ (fun y =>
  imp (Reached t x y) (MeetWidth (U t x y) (P t x y) t x y))))
.

Definition ReadLaw : Prop :=
allZ (fun d => allZ (fun e => allZ (fun t => allZ (fun x => allZ (fun y =>
  imp (ltZ zz t) (imp (MeetWidth d e t x y)
   (eqZ (mulZ (subZ d e) (U t x y)) (mulZ d (subZ (U t x y) (P t x y))))))))))
.

Definition SingleLaw : Prop :=
allZ (fun d => allZ (fun e => allZ (fun a => allZ (fun b => allZ (fun t => allZ (fun x => allZ (fun y =>
  imp (ltZ zz t) (imp (MeetWidth d e t x y) (imp (MeetWidth a b t x y)
    (eqZ (mulZ d b) (mulZ a e)))))))))))
.

Definition PivotLaw : Prop :=
both (Curve h2 westX c308) (both (Curve whole blueX blueY)
   (both (ltZ (Along h2 westX c308) zz) (ltZ zz (Along whole blueX blueY))))
.

Definition OutsideLaw : Prop :=
both (deny (Reached h2 westX c308)) (deny (Reached whole blueX blueY))
.

Definition PoleLaw : Prop :=
both (Curve h4 poleX poleY) (both (eqZ (U h4 poleX poleY) zz)
  (both (eqZ (V h4 poleX poleY) zz) (deny (eqZ (P h4 poleX poleY) zz))))
.

Theorem elimination_law : EliminationLaw.
Proof.
  intros t x y.
  unfold F,P,Q,U,V,Sq,h4,h687,h204,h141336,h296,h1282,h809700,h876,h792,
    h290,h1623,h245,h274110,h198825,h131857839,eqZ,double,addZ,subZ,mulZ. nia.
Qed.

Theorem system_law : SystemLaw.
Proof.
  intros d e t x y. unfold Rails,iffP,both,eqZ,P,Q,U,V,LevelA,LevelB,XA,YA,XB,YB,
    h687,h204,h141336,h296,h1282,h809700,h876,h792,c308,m379,c874,c1078,
    xA0,yA0,xB0,yB0,double,addZ,subZ,mulZ. split;intros [h k];split;nia.
Qed.

Theorem signature_law : SignatureLaw.
Proof. repeat split;vm_compute;reflexivity. Qed.

Theorem normal_law : NormalLaw.
Proof.
  intros t x y.
  assert (k:(deltaH*Sq (Along t x y)-Sq (Across t x y)-levelH*Sq t =
       3385261640*F t x y)%Z).
  { unfold F,Along,Across,Sq,h290,h1623,h245,h274110,h198825,h131857839,
     deltaH,h580,h163709175,levelH,addZ,subZ,mulZ. nia. }
  unfold Curve,Level,iffP,eqZ,subZ,mulZ,zz. nia.
Qed.

Theorem axis_law : AxisLaw.
Proof.
  intros t x y. unfold both,eqZ,Along,Across,deltaH,h580,h1623,h198825,h163709175,centerX,negZ,addZ,subZ,mulZ.
  split;nia.
Qed.

Lemma oblique (d e:Z) (dom:Domain d e) :
    (0<U (2*Rise d e) (HX d e) (HY d e) /\
     0<Along (2*Rise d e) (HX d e) (HY d e))%Z.
Proof.
  unfold Domain,both,ltZ,leZ,minQ,normQ,mulZ,zz in dom.
  assert (dd:(0<d*d)%Z) by nia.
  assert (de:(0<=d*e)%Z) by nia.
  assert (ee:(0<=e*e)%Z) by nia.
  assert (mx:(d*e<=d*d)%Z) by nia.
  unfold U,Along,HX,HY,Rise,LevelA,LevelB,XA,YA,XB,YB,h687,h580,h1623,h198825,
    c308,m379,c874,c1078,xA0,yA0,xB0,yB0,double,addZ,subZ,mulZ. split;nia.
Qed.

Theorem side_law : SideLaw.
Proof.
  intros d e t x y pt [dom [dx dy]].
  destruct (domain_info _ _ dom) as [_ [_ [_ [r _]]]].
  destruct (oblique _ _ dom) as [l v].
  unfold ltZ,zz in pt. unfold eqZ,mulZ,double in dx,dy.
  assert (k:(0<2*Rise d e)%Z) by lia.
  pose proof (Z.mul_pos_pos _ _ pt l) as a. pose proof (Z.mul_pos_pos _ _ pt v) as b.
  unfold both,ltZ,zz,U,Along,double,addZ,subZ,mulZ,h687,h580,h1623,h198825 in a,b |- *.
  split;apply (proj2 (Z.mul_lt_mono_pos_l _ _ _ k));nia.
Qed.

Lemma decode (t x y:Z) (ok:ArcHere t x y) :
    MeetWidth (U t x y) (P t x y) t x y.
Proof.
  destruct ok as [_ [curve dom]]. split. exact dom.
  apply (proj1 (meeting_law _ _ _ _ _ dom)). apply (proj2 (system_law _ _ _ _ _)).
  pose proof (elimination_law t x y) as l.
  unfold Curve,eqZ,zz in curve. unfold eqZ,mulZ,subZ in l. rewrite curve,Z.mul_0_r in l.
  unfold both,eqZ,mulZ. split;nia.
Qed.

Theorem arc_law : ArcLaw.
Proof.
  intros t x y. unfold iffP. rewrite (trace_law t x y). split.
  - intros [pt [d [e [dom h]]]].
    destruct (proj1 (system_law _ _ _ _ _) (proj2 (meeting_law _ _ _ _ _ dom) h)) as [a b].
    pose proof (proj1 (side_law _ _ _ _ _ pt (conj dom h))) as pu.
    unfold Domain,ltZ,leZ,both,minQ,normQ,mulZ,zz in dom.
    unfold eqZ,mulZ in a,b.
    split. exact pt. split.
    + pose proof (elimination_law t x y) as l.
      pose proof (f_equal (fun z=>(z*V t x y)%Z) a) as a1.
      pose proof (f_equal (fun z=>(z*U t x y)%Z) b) as b1.
      cbn beta in a1,b1.
      assert (k:(P t x y*V t x y-Q t x y*U t x y=0)%Z).
      { apply (Z.mul_reg_l _ _ d);nia. }
      unfold eqZ,mulZ,subZ,h4 in l. unfold Curve,eqZ,zz. nia.
    + split. exact pu. unfold ltZ,zz in pu. unfold both,leZ,mulZ,minQ,normQ.
      pose proof (Z.mul_le_mono_nonneg_r _ _ _ (Z.lt_le_incl _ _ pu) (proj1 (proj2 dom))).
      pose proof (Z.mul_le_mono_nonneg_r _ _ _ (Z.lt_le_incl _ _ pu) (proj2 (proj2 dom))).
      split;apply (proj2 (Z.mul_le_mono_pos_l _ _ _ (proj1 dom)));nia.
  - intros ok. split. exact (proj1 ok). exists (U t x y),(P t x y). exact (decode _ _ _ ok).
Qed.

Theorem inverse_law : InverseLaw.
Proof. intros t x y h. exact (decode _ _ _ (proj1 (arc_law _ _ _) h)). Qed.

Theorem read_law : ReadLaw.
Proof.
  intros d e t x y _ [dom h].
  destruct (proj1 (system_law _ _ _ _ _) (proj2 (meeting_law _ _ _ _ _ dom) h)) as [a _].
  unfold eqZ,mulZ,subZ in a |- *. nia.
Qed.

Theorem single_law : SingleLaw.
Proof.
  intros d e a b t x y pt h g.
  pose proof (proj1 (side_law _ _ _ _ _ pt h)) as p.
  pose proof (read_law _ _ _ _ _ pt h) as k.
  pose proof (read_law _ _ _ _ _ pt g) as j.
  unfold eqZ,mulZ,subZ in k,j. unfold ltZ,zz in p.
  pose proof (f_equal (fun z=>(a*z)%Z) k) as l.
  pose proof (f_equal (fun z=>(d*z)%Z) j) as r. cbn beta in l,r.
  unfold eqZ,mulZ. apply (Z.mul_reg_l _ _ (U t x y));nia.
Qed.

Theorem pivot_law : PivotLaw.
Proof. repeat split;vm_compute;reflexivity. Qed.

Theorem outside_law : OutsideLaw.
Proof.
  split;intro h.
  - pose proof (inverse_law _ _ _ h) as m.
    pose proof (proj2 (side_law _ _ _ _ _ (proj1 h) m)) as bad. vm_compute in bad. discriminate.
  - pose proof (proj2 (proj2 (proj1 (inverse_law _ _ _ h)))) as bad. vm_compute in bad.
    apply bad. reflexivity.
Qed.

Theorem pole_law : PoleLaw.
Proof. split. vm_compute. reflexivity. split. reflexivity. split. reflexivity. discriminate. Qed.
