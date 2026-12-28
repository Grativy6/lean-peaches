From Stdlib Require Import Arith Bool ZArith Lia List.
Import ListNotations.
Require Import SunflowerGaps OneBend BentTrial GentleTurn Clearance ThreeCorners FiveCorners SevenGate PivotBound MovingJoint TwoMidpoints.

Definition Best : nat -> nat -> Spot -> Spot -> Spot -> Prop :=
fun d e c a b => both (FieldFit d e c a b) (OnCurve (castZ d) (castZ e) c a b)
.

Definition Rails : Zed -> Zed -> Zed -> Zed -> Zed -> Prop :=
fun d e t x y => both
  (eqZ (double (addZ (mulZ (YA d e) x) (mulZ (XA d e) y))) (mulZ t (LevelA d e)))
  (eqZ (double (subZ (mulZ (YB d e) x) (mulZ (XB d e) y))) (mulZ t (LevelB d e)))
.

Definition HingeAt : Zed -> Zed -> Zed -> Zed -> Zed -> Prop :=
fun d e t x y => both (eqZ (mulZ (double (Rise d e)) x) (mulZ t (HX d e)))
    (eqZ (mulZ (double (Rise d e)) y) (mulZ t (HY d e)))
.

Definition Located : Zed -> Zed -> Zed -> nat -> Spot -> Prop :=
fun t x y d c => both (eqZ (mulZ t (xx c)) (mulZ (castZ d) x))
     (eqZ (mulZ t (yy c)) (mulZ (castZ d) y))
.

Definition Reached : Zed -> Zed -> Zed -> Prop :=
fun t x y => both (ltZ zz t)
  (someN (fun d => someN (fun e => someP (fun c => someP (fun a => someP (fun b =>
    both (Best d e c a b) (Located t x y d c)))))))
.

Definition Described : Zed -> Zed -> Zed -> Prop :=
fun t x y => both (ltZ zz t)
  (someZ (fun d => someZ (fun e => both (Domain d e) (HingeAt d e t x y))))
.

Definition ForcedLaw : Prop :=
allN (fun d => allN (fun e => allP (fun c => allP (fun a => allP (fun b =>
  imp (Best d e c a b) (Rails (castZ d) (castZ e) (castZ d) (xx c) (yy c)))))))
.

Definition MeetingLaw : Prop :=
allZ (fun d => allZ (fun e => allZ (fun t => allZ (fun x => allZ (fun y =>
  imp (Domain d e) (iffP (Rails d e t x y) (HingeAt d e t x y)))))))
.

Definition AttainLaw : Prop :=
allZ (fun d => allZ (fun e =>
  imp (Domain d e) (someN (fun j => someN (fun k => both (Aligned d e j k)
     (both (eqZ (castZ j) (ScaleD d e)) (Best j k (Hinge d e) (Gold d e) (Blue d e))))))))
.

Definition TraceLaw : Prop :=
allZ (fun t => allZ (fun x => allZ (fun y =>
  iffP (Reached t x y) (Described t x y))))
.

Lemma exact_pair (x X y Y:Z) (px:(0<X)%Z) (py:(0<y)%Z)
    (a:(X<=x)%Z) (b:(y<=Y)%Z) (eq:(Y*x-X*y=0)%Z) : x=X /\ y=Y.
Proof.
  assert (s:(Y*x=Y*X)%Z) by nia.
  split.
  - apply (Z.mul_reg_l _ _ Y);nia.
  - apply (Z.mul_reg_l _ _ X);nia.
Qed.

Lemma unmix (a b p q:Z) (ha:(0<=a)%Z) (hb:(0<=b)%Z) (hp:(0<p)%Z) (hq:(0<q)%Z)
    (eq:(a*p+b*q=0)%Z) : a=0%Z /\ b=0%Z.
Proof.
  assert (m:(a*p=0)%Z) by nia. assert (n:(b*q=0)%Z) by nia. split;nia.
Qed.

Lemma exact_rect (X Y U W x y z w i j u v:Z)
    (px:(0<X)%Z) (py:(0<y)%Z) (pz:(0<U)%Z) (pw:(0<w)%Z)
    (a:(X<=x)%Z) (b:(y<=Y)%Z) (c:(U<=z)%Z) (d:(w<=W)%Z)
    (pos:(0<X*U-Y*W)%Z) (fst:(j*x= -(i*y))%Z) (snd:(v*z=u*w)%Z)
    (pp:(0<i*u+j*v)%Z)
    (hit:((X*U-Y*W)*Z.abs (i*v-j*u)=(X*W+Y*U)*(i*u+j*v))%Z) :
    (x=X /\ y=Y) /\ (z=U /\ w=W).
Proof.
  destruct (rectangle _ _ _ _ _ _ _ _ px py pz pw a b c d pos) as [p' [dm _]].
  assert (eq:((i*v-j*u)*(x*z-y*w)=(i*u+j*v)*(x*w+y*z))%Z).
  { assert (id:((i*v-j*u)*(x*z-y*w)-(i*u+j*v)*(x*w+y*z)=
       (i*x-j*y)*(v*z-u*w)-(u*z+v*w)*(j*x+i*y))%Z) by ring.
    rewrite snd,fst,Z.sub_diag,Z.add_opp_diag_l,!Z.mul_0_r in id. lia. }
  assert (good:(0<i*v-j*u)%Z).
  { apply (proj2 (Z.mul_lt_mono_pos_r _ _ _ p')). rewrite Z.mul_0_l,eq. exact (Z.mul_pos_pos _ _ pp dm). }
  rewrite Z.abs_eq in hit by lia.
  assert (tie:((X*U-Y*W)*(x*w+y*z)=(X*W+Y*U)*(x*z-y*w))%Z).
  { apply (Z.mul_reg_l _ _ (i*u+j*v));[lia|].
    rewrite (Z.mul_comm (X*U-Y*W) _),Z.mul_assoc,<-eq.
    replace ((i*v-j*u)*(x*z-y*w)*(X*U-Y*W))%Z with ((X*U-Y*W)*(i*v-j*u)*(x*z-y*w))%Z by ring.
    rewrite hit. ring. }
  assert (id:((X*W+Y*U)*(x*z-y*w)-(X*U-Y*W)*(x*w+y*z)=
     (Y*x-X*y)*(U*z+W*w)+(W*z-U*w)*(X*x+Y*y))%Z) by ring.
  rewrite tie,Z.sub_diag in id.
  destruct (unmix (Y*x-X*y) (W*z-U*w) (U*z+W*w) (X*x+Y*y) ltac:(nia) ltac:(nia) ltac:(nia) ltac:(nia) (eq_sym id)) as [l r].
  split. exact (exact_pair _ _ _ _ px py a b l). exact (exact_pair _ _ _ _ pz pw c d r).
Qed.

Lemma midpoint (c a p r:Spot) (arm:Arm c a)
    (one: (Ydiff c a*xx p+ -Xdiff c a*yy p=Ydiff c a*xx c+ -Xdiff c a*yy c)%Z)
    (two: (Ydiff c a*xx r+ -Xdiff c a*yy r=Ydiff c a*xx c+ -Xdiff c a*yy c)%Z)
    (dx:(0<xx r-xx p)%Z) :
    ((yy p-yy r)*(2*xx c-(xx p+xx r))+(xx r-xx p)*(2*yy c-(yy p+yy r))=0)%Z.
Proof.
  assert (nx:Xdiff c a<>0%Z).
  { intro zero. assert (hy:Ydiff c a=0%Z).
    { apply (Z.mul_reg_r _ _ (xx r-xx p)); [lia|]. rewrite zero in one,two. nia. }
    apply arm. unfold eqZ,Norm,addZ,mag,negZ,zz. rewrite zero,hy. reflexivity. }
  apply (Z.mul_reg_l _ _ (Xdiff c a));[exact nx|].
  pose proof (f_equal (fun k=>(k*(xx r-xx c))%Z) one) as h1.
  pose proof (f_equal (fun k=>(k*(xx p-xx c))%Z) two) as h2.
  cbn beta in h1,h2. nia.
Qed.

Lemma rails (d e:nat) (c a b:Spot) (dom:Domain (castZ d) (castZ e))
    (pattern:Pattern d e c a b) (pos:ltZ zz (Product c a b))
    (ha:Arm c a) (hb:Arm c b) (hit:OnCurve (castZ d) (castZ e) c a b) :
    Rails (castZ d) (castZ e) (castZ d) (xx c) (yy c).
Proof.
  destruct pattern as [q [start [_ finish]]].
  destruct (q west (or_introl eq_refl)) as [p [hp [ps _]]].
  destruct (q northQ (or_intror (or_intror (or_introl eq_refl)))) as [r [hr [rs _]]].
  destruct start as [s [hs [ss _]]]. destruct finish as [t [ht [ts _]]].
  unfold OnLine,eqZ,Dot,addZ,mulZ,negZ in ps,rs,ss,ts.
  assert (first:(Ydiff c a*(xx r-xx p)= -(Xdiff c a*(yy p-yy r)))%Z) by nia.
  assert (second:(Ydiff c b*(xx t-xx s)=Xdiff c b*(yy t-yy s))%Z) by nia.
  pose proof (box _ _ _ _ hp) as bp. pose proof (box _ _ _ _ hr) as br.
  pose proof (box _ _ _ _ hs) as bs. pose proof (box _ _ _ _ ht) as bt.
  unfold west,northQ,startB,finishB,xx,yy in bp,br,bs,bt. cbn [fst snd] in bp,br,bs,bt.
  pose proof (proj1 (shape_law _ _ dom)) as g.
  unfold Domain,both,ltZ,leZ,zz,mulZ,minQ,normQ,castZ in dom.
  assert (e1:(0<XA (castZ d) (castZ e) /\ 0<yy p-yy r /\
    0<XB (castZ d) (castZ e) /\ 0<yy t-yy s /\
    XA (castZ d) (castZ e)<=xx r-xx p /\ yy p-yy r<=YA (castZ d) (castZ e) /\
    XB (castZ d) (castZ e)<=xx t-xx s /\ yy t-yy s<=YB (castZ d) (castZ e))%Z).
  { unfold XA,YA,XB,YB,xA0,yA0,xB0,yB0,xx,yy,addZ,subZ,mulZ,castZ. lia. }
  destruct e1 as [u [v [j [k [f [i [l m]]]]]]].
  destruct (exact_rect _ _ _ _ _ _ _ _ _ _ _ _ u v j k f i l m g first second pos hit)
    as [[ax ay] [bx byy]].
  pose proof (midpoint c a p r ha ps rs ltac:(lia)) as t1.
  pose proof (midpoint c b s t hb ss ts ltac:(lia)) as t2.
  assert (sx:(xx p+xx r= -379*castZ d)%Z)
    by (unfold XA,xA0,castZ,subZ,mulZ,xx in ax |- *;lia).
  assert (sy:(yy p+yy r=308*castZ d)%Z)
    by (unfold YA,yA0,castZ,addZ,mulZ,yy in ay |- *;lia).
  assert (tx:(xx s+xx t=874*castZ d)%Z)
    by (unfold XB,xB0,castZ,subZ,mulZ,xx in bx |- *;lia).
  assert (ty:(yy s+yy t= -1078*castZ d)%Z)
    by (unfold YB,yB0,castZ,addZ,mulZ,yy in byy |- *;lia).
  rewrite sx,sy,ax,ay in t1.
  replace (yy s-yy t)%Z with (-YB (castZ d) (castZ e))%Z in t2 by lia.
  rewrite tx,ty,bx in t2.
  unfold Rails,both,eqZ,LevelA,LevelB,c308,m379,c874,c1078,double,addZ,subZ,mulZ.
  split;nia.
Qed.

Theorem forced_law : ForcedLaw.
Proof.
  intros d e c a b [fit hit].
  pose proof (width_range_law _ _ _ _ _ fit) as dom.
  pose proof (positive_law _ _ _ _ _ fit) as pos.
  assert (near:NearTurn c a b).
  { destruct (Z_le_dec (nine*Product c a b) (five*mag (Area c a b))) as [h|h]. exact h.
    destruct (shape_law _ _ dom) as [pk pr].
    exact (False_rect _ (Z.lt_neq _ _ (below_gate _ _ _ _ pk pr pos h) hit)). }
  pose proof (orientation_law _ _ _ _ _ fit near) as q.
  destruct fit as [m [[_ [_ [ha [hb _]]]] _]]. destruct q as [r|r].
  - exact (rails _ _ _ _ _ dom r pos ha hb hit).
  - destruct (FiveCorners.swap c a b) as [p k].
    apply (rails _ _ _ _ _ dom r ltac:(now rewrite p) hb ha).
    unfold OnCurve. now rewrite p,k.
Qed.

Theorem meeting_law : MeetingLaw.
Proof.
  intros d e t x y dom.
  assert (sep:(0<Rise d e)%Z) by (destruct (domain_info _ _ dom) as [_ [_ [_ [h _]]]]; exact h).
  unfold Rails,HingeAt,both,eqZ,mulZ,double,iffP,addZ,subZ. split.
  - intros [a b].
    pose proof (f_equal (fun z=>(XB d e*z)%Z) a) as f.
    pose proof (f_equal (fun z=>(XA d e*z)%Z) b) as g.
    pose proof (f_equal (fun z=>(YB d e*z)%Z) a) as i.
    pose proof (f_equal (fun z=>(YA d e*z)%Z) b) as j.
    cbn beta in f,g,i,j. unfold Rise,HX,HY,addZ,subZ,mulZ. split;nia.
  - intros [a b].
    pose proof (f_equal (fun z=>(YA d e*z)%Z) a) as f.
    pose proof (f_equal (fun z=>(XA d e*z)%Z) b) as g.
    pose proof (f_equal (fun z=>(YB d e*z)%Z) a) as i.
    pose proof (f_equal (fun z=>(XB d e*z)%Z) b) as j.
    cbn beta in f,g,i,j. unfold Rise,HX,HY,addZ,subZ,mulZ in f,g,i,j.
    split;apply (Z.mul_reg_l _ _ (Rise d e)); try lia; unfold Rise,addZ,mulZ;nia.
Qed.

Theorem attain_law : AttainLaw.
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
  assert (s:Aligned d e i j).
  { unfold Aligned,eqZ,mulZ,castZ. rewrite di,ej. unfold ScaleD,ScaleE,double,mulZ. nia. }
  exists i,j. split. exact s. split. exact di. split.
  - exists (inMask GentleTurn.chosen). split.
    + split. unfold positive. lia. split. unfold below. lia. split. exact ga. split. exact bl.
      intros p hp. destruct (hits p (in_points _ _ hp)) as [z [cell seg]].
      exists z. split. unfold InCell,castZ. rewrite di,ej. exact cell. exact seg.
    + unfold below,sevenN. rewrite count_seven. reflexivity.
  - pose proof (equality_law d e h) as eq.
    destruct (rescale_law _ _ _ _ s) as [l1 l2].
    unfold OnCurve,eqZ,castZ,mulZ in eq |- *. unfold eqZ,castZ,mulZ in l1,l2.
    pose proof (Z.mul_pos_pos _ _ pos pos) as dp.
    apply (Z.mul_reg_l _ _ (d*d));[exact (Z.neq_sym _ _ (Z.lt_neq _ _ dp))|].
    rewrite (Z.mul_assoc _ (Run _ _) _),<-l2,<- (Z.mul_assoc _ (Run _ _) _),eq.
    rewrite (Z.mul_assoc _ (Rise _ _) _),l1. nia.
Qed.

Theorem trace_law : TraceLaw.
Proof.
  intros t x y. split.
  - intros [pt [d [e [c [a [b [best whereAt]]]]]]].
    pose proof (width_range_law _ _ _ _ _ (proj1 best)) as dom.
    pose proof (proj1 (meeting_law _ _ _ _ _ dom) (forced_law d e c a b best)) as h.
    split. exact pt. exists (castZ d),(castZ e). split. exact dom.
    unfold Located,both,eqZ,mulZ in whereAt. destruct whereAt as [dx dy].
    unfold HingeAt,both,eqZ,mulZ in h |- *. destruct h as [u v].
    pose proof (proj1 dom) as pos. unfold ltZ,zz in pos.
    pose proof (f_equal (fun r=>(double (Rise (castZ d) (castZ e))*r)%Z) dx) as kx.
    pose proof (f_equal (fun r=>(double (Rise (castZ d) (castZ e))*r)%Z) dy) as ky.
    pose proof (f_equal (fun r=>(t*r)%Z) u) as jx.
    pose proof (f_equal (fun r=>(t*r)%Z) v) as jy.
    cbn beta in kx,ky,jx,jy. split;apply (Z.mul_reg_l _ _ (castZ d));nia.
  - intros [pt [d [e [dom [a b]]]]].
    destruct (attain_law d e dom) as [i [j [_ [scale f]]]].
    split. exact pt. exists i,j,(Hinge d e),(Gold d e),(Blue d e). split. exact f.
    unfold eqZ,mulZ,double in a,b.
    pose proof (f_equal (fun r=>(big*d*r)%Z) a) as u.
    pose proof (f_equal (fun r=>(big*d*r)%Z) b) as v. cbn beta in u,v.
    unfold Located,both,eqZ. rewrite scale.
    unfold Hinge,xx,yy,point,ScaleD,Stretch,double,mulZ. cbn [fst snd]. split;nia.
Qed.
