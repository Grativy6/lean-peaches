From Stdlib Require Import Arith Bool ZArith Lia List.
Import ListNotations.
Require Import SunflowerGaps OneBend BentTrial GentleTurn Clearance ThreeCorners FiveCorners SevenGate PivotBound.

Definition point (x y:Zed) : Spot := (x,y).
Definition otherQ : Spot := ((-249)%Z,168%Z).
Definition big : Zed := 658026%Z.
Definition tenZ : Zed := 10%Z.
Definition m379 : Zed := 379%Z.
Definition c308 : Zed := 308%Z.
Definition c874 : Zed := 874%Z.
Definition c1078 : Zed := 1078%Z.
Definition r2a : Zed := 280224%Z.
Definition r2b : Zed := 122598%Z.
Definition r57a : Zed := 1499532%Z.
Definition r57b : Zed := 1670502%Z.
Definition r54a : Zed := 94680%Z.
Definition r54b : Zed := 246168%Z.

Definition LevelA : Zed -> Zed -> Zed :=
fun d e => subZ (mulZ c308 (XA d e)) (mulZ m379 (YA d e))
.

Definition LevelB : Zed -> Zed -> Zed :=
fun d e => addZ (mulZ c874 (YB d e)) (mulZ c1078 (XB d e))
.

Definition HX : Zed -> Zed -> Zed :=
fun d e => addZ (mulZ (XB d e) (LevelA d e)) (mulZ (XA d e) (LevelB d e))
.

Definition HY : Zed -> Zed -> Zed :=
fun d e => subZ (mulZ (YB d e) (LevelA d e)) (mulZ (YA d e) (LevelB d e))
.

Definition Stretch : Zed -> Zed -> Zed :=
fun d e => mulZ big (Rise d e)
.

Definition ScaleD : Zed -> Zed -> Zed :=
fun d e => double (mulZ (Stretch d e) d)
.

Definition ScaleE : Zed -> Zed -> Zed :=
fun d e => double (mulZ (Stretch d e) e)
.

Definition LengthFactor : Zed -> Zed -> Zed :=
fun d e => mulZ tenZ (Stretch d e)
.

Definition ShiftTwo : Zed -> Zed -> Zed :=
fun d e => subZ (mulZ r2b e) (mulZ r2a d)
.

Definition ShiftLast : Zed -> Zed -> Zed :=
fun d e => subZ (mulZ r57a d) (mulZ r57b e)
.

Definition ShiftMiddle : Zed -> Zed -> Zed :=
fun d e => subZ (mulZ r54b e) (mulZ r54a d)
.

Definition Hinge : Zed -> Zed -> Spot :=
fun d e => point (mulZ (mulZ big d) (HX d e)) (mulZ (mulZ big d) (HY d e))
.

Definition Blade : Spot -> Zed -> Zed -> Zed -> Spot :=
fun c f u v => point (subZ (xx c) (mulZ f v)) (addZ (yy c) (mulZ f u))
.

Definition Gold : Zed -> Zed -> Spot :=
fun d e => Blade (Hinge d e) (LengthFactor d e) (YA d e) (XA d e)
.

Definition Blue : Zed -> Zed -> Spot :=
fun d e => Blade (Hinge d e) (LengthFactor d e) (negZ (YB d e)) (XB d e)
.

Definition Placed : Zed -> Zed -> Spot -> Zed -> Zed -> Spot :=
fun d e p j k => point
   (mulZ (Rise d e) (addZ (mulZ (double (mulZ big d)) (xx p)) j))
   (mulZ (Rise d e) (addZ (mulZ (double (mulZ big d)) (yy p)) k))
.

Definition Contact : Zed -> Zed -> Spot -> Spot -> Zed -> Zed -> Prop :=
fun d e a p j k => both (BinaryCell (ScaleD d e) (ScaleE d e) p (Placed d e p j k))
   (Segment (Hinge d e) a (Placed d e p j k))
.

Definition Frame : Zed -> Zed -> Prop :=
fun d e => both (Arm (Hinge d e) (Gold d e)) (both (Arm (Hinge d e) (Blue d e))
  (allP (fun p => imp (member chosen p) (someP (fun z => both
   (BinaryCell (ScaleD d e) (ScaleE d e) p z)
   (either (Segment (Hinge d e) (Gold d e) z) (Segment (Hinge d e) (Blue d e) z)))))))
.

Definition Aligned : Zed -> Zed -> nat -> nat -> Prop :=
fun d e j k => eqZ (mulZ (castZ j) e) (mulZ (castZ k) d)
.

Definition AtWidthRatio : Zed -> Zed -> Spot -> Spot -> Spot -> Mask -> Prop :=
fun d e c a b m => someN (fun j => someN (fun k => both (Aligned d e j k) (Large j k c a b m)))
.

Definition GoldLaw : Prop :=
allZ (fun d => allZ (fun e =>
  imp (Domain d e) (both
   (Contact d e (Gold d e) west (mulZ big e) (mulZ big e))
   (both (Contact d e (Gold d e) otherQ (ShiftTwo d e) (ShiftTwo d e))
   (both (Contact d e (Gold d e) northQ (negZ (mulZ big e)) (negZ (mulZ big e)))
   (Contact d e (Gold d e) east (ShiftLast d e) (ShiftLast d e)))))))
.

Definition BlueLaw : Prop :=
allZ (fun d => allZ (fun e =>
  imp (Domain d e) (both
   (Contact d e (Blue d e) startB (mulZ big e) (negZ (mulZ big e)))
   (both (Contact d e (Blue d e) middleB (ShiftMiddle d e) (negZ (ShiftMiddle d e)))
   (Contact d e (Blue d e) finishB (negZ (mulZ big e)) (mulZ big e))))))
.

Definition FifthLaw : Prop :=
allZ (fun d => allZ (fun e =>
  imp (Domain d e) (both (ltZ (mag (ShiftTwo d e)) (mulZ big e))
   (both (ltZ (mag (ShiftMiddle d e)) (mulZ big e))
    (iffP (eqZ (mag (ShiftLast d e)) (mulZ big e)) (eqZ (mulZ minQ d) (mulZ normQ e)))))))
.

Definition FrameLaw : Prop :=
allZ (fun d => allZ (fun e =>
  imp (Domain d e) (Frame d e)))
.

Definition ConstructionLaw : Prop :=
allZ (fun d => allZ (fun e =>
  imp (Domain d e) (AtWidthRatio d e (Hinge d e) (Gold d e) (Blue d e) (inMask chosen))))
.

Definition EqualityLaw : Prop :=
allZ (fun d => allZ (fun e =>
  imp (Domain d e) (OnCurve d e (Hinge d e) (Gold d e) (Blue d e))))
.

Lemma domain_info (d e:Z) (h:Domain d e) :
    (0<d /\ 0<=e /\ e<=d /\ 0<Rise d e /\ 0<Stretch d e /\
    395*d<=XA d e /\ 395*d<=XB d e /\ 1400*Rise d e<HX d e /\ HX d e<1800*Rise d e)%Z.
Proof.
  unfold Domain,both,ltZ,leZ,zz,mulZ,minQ,normQ in h.
  assert (a:(0<d*d)%Z) by nia.
  assert (b:(0<=d*e)%Z) by nia.
  assert (c:(d*e<=d*d)%Z) by nia.
  assert (g:(0<=e*e)%Z) by nia.
  assert (f:(e*e<=d*e)%Z) by nia.
  unfold HX,LevelA,LevelB,Stretch,Rise,XA,YA,XB,YB,big,m379,c308,c874,c1078,xA0,yA0,xB0,yB0,addZ,mulZ,subZ.
  repeat split;nia.
Qed.

Lemma segment (c p:Spot) (f u v:Z) (hv:(0<v)%Z)
    (line:(u*xx p+v*yy p=u*xx c+v*yy c)%Z)
    (xl:(xx c-f*v<=xx p)%Z) (xr:(xx p<=xx c)%Z) :
    Segment c (Blade c f u v) p.
Proof.
  assert (a:(u*(xx c-xx p)=v*(yy p-yy c))%Z) by nia.
  assert (b:(u*(xx p-(xx c-f*v))=v*(yy c+f*u-yy p))%Z) by nia.
  assert (sy:((yy c<=yy p /\ yy p<=yy c+f*u) \/ (yy c+f*u<=yy p /\ yy p<=yy c))%Z).
  { destruct (Z_le_gt_dec 0 u) as [g|g].
    - pose proof (Z.mul_nonneg_nonneg u (xx c-xx p) g ltac:(lia)).
      pose proof (Z.mul_nonneg_nonneg u (xx p-(xx c-f*v)) g ltac:(lia)).
      left. split;nia.
    - pose proof (Z.mul_nonneg_nonneg (-u) (xx c-xx p) ltac:(lia) ltac:(lia)).
      pose proof (Z.mul_nonneg_nonneg (-u) (xx p-(xx c-f*v)) ltac:(lia) ltac:(lia)).
      right. split;nia. }
  split.
  - pose proof (f_equal (fun r=>(f*r)%Z) line) as t. cbn beta in t.
    unfold OnLine,eqZ,Dot,Blade,point,negZ,Xdiff,Ydiff,addZ,subZ,mulZ,xx,yy.
    unfold xx,yy in t. cbn [fst snd]. nia.
  - split. right. exact (conj xl xr). exact sy.
Qed.

Lemma scaled_box (d e x t z:Z) (ht:(0<t)%Z) (hz:(- (big*e)<=z<=big*e)%Z) :
  (Z.abs (2*(2*big*t*d*x-t*((big*d+big*d)*x+z)))<=2*big*t*e)%Z.
Proof.
  pose proof (Z.mul_le_mono_nonneg_l _ _ _ (Z.lt_le_incl _ _ ht) (proj1 hz)).
  pose proof (Z.mul_le_mono_nonneg_l _ _ _ (Z.lt_le_incl _ _ ht) (proj2 hz)).
  apply Z.abs_le. nia.
Qed.

Lemma reach_x (d e x t j h v:Z)
    (pd:(0<d)%Z) (sm:(e<=d)%Z) (ht:(0<t)%Z)
    (lo:(1400*t<h)%Z) (hi:(h<1800*t)%Z) (wide:(395*d<=v)%Z)
    (px:(-510<=x<=635)%Z) (bj:(-(big*e)<=j<=big*e)%Z) :
    (big*d*h-10*(big*t)*v<=t*((big*d+big*d)*x+j)<=big*d*h)%Z.
Proof.
  assert (bd:(0<big*d)%Z) by (unfold big;nia).
  assert (bt:(0<big*t)%Z) by (unfold big;nia).
  assert (lx:(-(1021*(big*d))<=(big*d+big*d)*x+j)%Z) by (unfold big in *;nia).
  assert (rx:((big*d+big*d)*x+j<=1271*(big*d))%Z) by (unfold big in *;nia).
  pose proof (proj1 (Z.mul_lt_mono_pos_l _ _ _ bd) lo).
  pose proof (proj1 (Z.mul_lt_mono_pos_l _ _ _ bd) hi).
  pose proof (Z.mul_le_mono_nonneg_l _ _ _ (Z.lt_le_incl _ _ ht) lx).
  pose proof (Z.mul_le_mono_nonneg_l _ _ _ (Z.lt_le_incl _ _ ht) rx).
  pose proof (Z.mul_le_mono_nonneg_l _ _ _ (Z.lt_le_incl _ _ bt) wide).
  pose proof (Z.mul_pos_pos _ _ bd ht). split;nia.
Qed.

Lemma hit (d e:Z) (dom:Domain d e) (p:Spot) (u v j k L:Z)
    (wide:(395*d<=v)%Z) (px:(-510<=xx p<=635)%Z)
    (bj:(-(big*e)<=j<=big*e)%Z) (bk:(-(big*e)<=k<=big*e)%Z)
    (eq:(u*(2*big*d*xx p+j)+v*(2*big*d*yy p+k)=big*d*L)%Z)
    (joint:(u*HX d e+v*HY d e=Rise d e*L)%Z) :
    Contact d e (Blade (Hinge d e) (LengthFactor d e) u v) p j k.
Proof.
  destruct (domain_info _ _ dom) as [pd [_ [sm [ht [_ [_ [_ [lo hi]]]]]]]].
  pose proof (reach_x d e _ _ _ _ _ pd sm ht lo hi wide px bj) as span.
  split.
  - pose proof (scaled_box d e (xx p) _ _ ht bj) as a.
    pose proof (scaled_box d e (yy p) _ _ ht bk) as b.
    unfold BinaryCell,both,Placed,point,leZ,mag,ScaleD,ScaleE,Stretch,mulZ,subZ,addZ,double,xx,yy.
    unfold xx in a. unfold yy in b. cbn [fst snd]. split;apply Z.abs_le;apply Z.abs_le in a,b;nia.
  - apply segment. lia.
    + pose proof (f_equal (fun z=>(Rise d e*z)%Z) eq) as e1.
      pose proof (f_equal (fun z=>(big*d*z)%Z) joint) as e2. cbn beta in e1,e2.
      unfold Hinge,Placed,point,xx,yy,mulZ,addZ,double. unfold xx,yy in e1. cbn [fst snd]. nia.
    + exact (proj1 span).
    + exact (proj2 span).
Qed.

Theorem gold_law : GoldLaw.
Proof.
  intros d e dom.
  destruct (domain_info d e dom) as [pos [en [sm [ht [st [a [b _]]]]]]].
  assert (joint:(YA d e*HX d e+XA d e*HY d e=Rise d e*LevelA d e)%Z).
  { unfold HX,HY,Rise,mulZ,addZ,subZ. ring. }
  pose proof dom as h. unfold Domain,both,ltZ,leZ,minQ,normQ,zz,mulZ in h.
  refine (conj _ (conj _ (conj _ _))).
  all: unfold Gold.
  all: apply (hit d e dom _ _ _ _ _ (LevelA d e) a);try exact joint.
  all: unfold ShiftTwo,ShiftLast,ShiftMiddle,r2a,r2b,r54a,r54b,r57a,r57b,LevelA,LevelB,XA,XB,YA,YB,xA0,xB0,yA0,yB0,c308,m379,c874,c1078,xx,yy,west,northQ,east,otherQ,startB,middleB,finishB,big,mulZ,addZ,subZ,negZ;cbn [fst snd].
  all: lazymatch goal with | |- _ = _ => ring | _ => lia end.
Qed.

Theorem blue_law : BlueLaw.
Proof.
  intros d e dom.
  destruct (domain_info d e dom) as [pos [en [sm [ht [st [a [b _]]]]]]].
  assert (joint:((-YB d e)*HX d e+XB d e*HY d e=Rise d e*(-LevelB d e))%Z).
  { unfold HX,HY,Rise,mulZ,addZ,subZ. ring. }
  pose proof dom as h. unfold Domain,both,ltZ,leZ,minQ,normQ,zz,mulZ in h.
  refine (conj _ (conj _ _)).
  all: unfold Blue.
  all: apply (hit d e dom _ _ _ _ _ (-LevelB d e) b);try exact joint.
  all: unfold ShiftTwo,ShiftLast,ShiftMiddle,r2a,r2b,r54a,r54b,r57a,r57b,LevelA,LevelB,XA,XB,YA,YB,xA0,xB0,yA0,yB0,c308,m379,c874,c1078,xx,yy,west,northQ,east,otherQ,startB,middleB,finishB,big,mulZ,addZ,subZ,negZ;cbn [fst snd].
  all: lazymatch goal with | |- _ = _ => ring | _ => lia end.
Qed.

Theorem fifth_law : FifthLaw.
Proof.
  intros d e h. unfold Domain,both,ltZ,leZ,minQ,normQ,zz,mulZ in h.
  unfold both,iffP,ltZ,eqZ,mag,minQ,normQ,ShiftTwo,ShiftLast,ShiftMiddle,r2a,r2b,r54a,r54b,r57a,r57b,mulZ,subZ,big.
  lia.
Qed.

Lemma blade_arm (c:Spot) (f u v:Z) (hf:(0<f)%Z) (hv:(0<v)%Z) : Arm c (Blade c f u v).
Proof.
  unfold Arm,Proper,deny,eqZ,Norm,mag,negZ,Xdiff,Ydiff,Blade,point,xx,yy,addZ,subZ,mulZ,zz.
  cbn [fst snd]. pose proof (Z.mul_pos_pos _ _ hf hv). lia.
Qed.

Theorem frame_law : FrameLaw.
Proof.
  intros d e h. destruct (domain_info _ _ h) as [pos [_ [_ [_ [st [a [b _]]]]]]].
  assert (f:(0<LengthFactor d e)%Z) by (unfold LengthFactor,tenZ,mulZ;lia).
  split. apply blade_arm. exact f. lia.
  split. apply blade_arm. exact f. lia.
  destruct (gold_law _ _ h) as [g1 [g2 [g3 g4]]].
  destruct (blue_law _ _ h) as [b1 [b2 b3]].
  intros p hp. destruct hp as [v|[v|[v|[v|[v|[v|[v|v]]]]]]];try contradiction;subst p.
  - eexists. split. exact (proj1 g1). left. exact (proj2 g1).
  - eexists. split. exact (proj1 g2). left. exact (proj2 g2).
  - eexists. split. exact (proj1 g3). left. exact (proj2 g3).
  - eexists. split. exact (proj1 g4). left. exact (proj2 g4).
  - eexists. split. exact (proj1 b1). right. exact (proj2 b1).
  - eexists. split. exact (proj1 b2). right. exact (proj2 b2).
  - eexists. split. exact (proj1 b3). right. exact (proj2 b3).
Qed.

Theorem construction_law : ConstructionLaw.
Proof.
  intros d e h.
  destruct (domain_info _ _ h) as [pos [en [sm [_ [st _]]]]].
  destruct (frame_law _ _ h) as [ga [bl hits]].
  assert (du:(0<ScaleD d e)%Z) by (unfold ScaleD,double,mulZ;nia).
  assert (ev:(0<=ScaleE d e)%Z) by (unfold ScaleE,double,mulZ;nia).
  assert (uv:(ScaleE d e<=ScaleD d e)%Z) by (unfold ScaleD,ScaleE,double,mulZ;nia).
  pose (i:=Z.to_nat (ScaleD d e)). pose (j:=Z.to_nat (ScaleE d e)).
  assert (di:Z.of_nat i=ScaleD d e) by (unfold i;lia).
  assert (ej:Z.of_nat j=ScaleE d e) by (unfold j;lia).
  exists i,j. split.
  - unfold Aligned,eqZ,mulZ,castZ. rewrite di,ej. unfold ScaleD,ScaleE,double,mulZ. nia.
  - split.
    + split. unfold positive. lia. split. unfold below. lia. split. exact ga. split. exact bl.
      intros p hp. destruct (hits p (in_points _ _ hp)) as [z [cell seg]].
      exists z. split. unfold InCell,castZ. rewrite di,ej. exact cell. exact seg.
    + unfold below,sevenN. rewrite count_seven. reflexivity.
Qed.

Lemma algebra (c:Spot) (x y z w f:Z) (hp:(0<x*w+y*z)%Z) (hf:(0<f)%Z) :
    ((x*z-y*w)*mag (Area c (Blade c f y x) (Blade c f (-w) z)) =
     (x*w+y*z)*Product c (Blade c f y x) (Blade c f (-w) z))%Z.
Proof.
  assert (ar:Area c (Blade c f y x) (Blade c f (-w)%Z z)=(f*f*(x*w+y*z))%Z).
  { unfold Area,Blade,point,Xdiff,Ydiff,addZ,subZ,mulZ,xx,yy. cbn [fst snd]. nia. }
  assert (pd:Product c (Blade c f y x) (Blade c f (-w)%Z z)=(f*f*(x*z-y*w))%Z).
  { unfold Product,Blade,point,Xdiff,Ydiff,addZ,subZ,mulZ,xx,yy. cbn [fst snd]. nia. }
  unfold mag. rewrite ar,pd,Z.abs_eq. nia.
  exact (Z.lt_le_incl _ _ (Z.mul_pos_pos _ _ (Z.mul_pos_pos _ _ hf hf) hp)).
Qed.

Theorem equality_law : EqualityLaw.
Proof.
  intros d e dom. destruct (domain_info _ _ dom) as [_ [_ [_ [r [h _]]]]].
  exact (algebra (Hinge d e) (XA d e) (YA d e) (XB d e) (YB d e) (LengthFactor d e)
    r ltac:(unfold LengthFactor,tenZ,mulZ;lia)).
Qed.
