From Stdlib Require Import Arith Bool ZArith Lia List.
Import ListNotations.
Require Import SunflowerGaps OneBend BentTrial GentleTurn Clearance ThreeCorners FiveCorners SevenGate.

Definition xA0 : Zed := 641%Z.
Definition yA0 : Zed := 148%Z.
Definition xB0 : Zed := 396%Z.
Definition yB0 : Zed := 438%Z.

Definition Domain : Zed -> Zed -> Prop :=
fun d e => both (ltZ zz d) (both (leZ (mulZ minQ d) (mulZ normQ e)) (leZ e d))
.

Definition XA : Zed -> Zed -> Zed :=
fun d e => subZ (mulZ xA0 d) e
.

Definition YA : Zed -> Zed -> Zed :=
fun d e => addZ (mulZ yA0 d) e
.

Definition XB : Zed -> Zed -> Zed :=
fun d e => subZ (mulZ xB0 d) e
.

Definition YB : Zed -> Zed -> Zed :=
fun d e => addZ (mulZ yB0 d) e
.

Definition Rise : Zed -> Zed -> Zed :=
fun d e => addZ (mulZ (XA d e) (YB d e)) (mulZ (YA d e) (XB d e))
.

Definition Run : Zed -> Zed -> Zed :=
fun d e => subZ (mulZ (XA d e) (XB d e)) (mulZ (YA d e) (YB d e))
.

Definition InsideCurve : Zed -> Zed -> Spot -> Spot -> Spot -> Prop :=
fun d e c a b => leZ (mulZ (Run d e) (mag (Area c a b))) (mulZ (Rise d e) (Product c a b))
.

Definition OnCurve : Zed -> Zed -> Spot -> Spot -> Spot -> Prop :=
fun d e c a b => eqZ (mulZ (Run d e) (mag (Area c a b))) (mulZ (Rise d e) (Product c a b))
.

Definition ShapeLaw : Prop :=
allZ (fun d => allZ (fun e =>
  imp (Domain d e) (both (ltZ zz (Run d e)) (ltZ (mulZ nine (Run d e)) (mulZ five (Rise d e))))))
.

Definition WidthRangeLaw : Prop :=
allN (fun d => allN (fun e => allP (fun c => allP (fun a => allP (fun b =>
  imp (FieldFit d e c a b) (Domain (castZ d) (castZ e)))))))
.

Definition BoundLaw : Prop :=
allN (fun d => allN (fun e => allP (fun c => allP (fun a => allP (fun b =>
  imp (FieldFit d e c a b) (InsideCurve (castZ d) (castZ e) c a b))))))
.

Definition UniqueLaw : Prop :=
allN (fun d => allN (fun e => allP (fun c => allP (fun a => allP (fun b => allM (fun m =>
  imp (Large d e c a b m) (imp (OnCurve (castZ d) (castZ e) c a b) (Rows m))))))))
.

Theorem shape_law : ShapeLaw.
Proof.
  intros d e h. unfold Domain,both,leZ,ltZ,zz,minQ,normQ,mulZ in h.
  assert (lo:(d*d <= 2*d*e)%Z) by nia.
  assert (hi:(e*e <= d*e)%Z) by nia.
  unfold both,ltZ,zz,five,nine,Rise,Run,XA,YA,XB,YB,xA0,yA0,xB0,yB0,mulZ,subZ,addZ.
  split;nia.
Qed.

Theorem width_range_law : WidthRangeLaw.
Proof.
  intros d e c a b [m [tr many]].
  pose proof (width_law d e (ex_intro _ m
    (conj (ex_intro _ c (ex_intro _ a (ex_intro _ b tr))) many))) as low.
  destruct tr as [pos [sm _]]. unfold positive in pos. unfold below in sm.
  split. unfold ltZ,zz,castZ. lia. split. exact low. unfold leZ,castZ. lia.
Qed.

Lemma rectangle (X Y U W x y z w : Z)
    (px:(0<X)%Z) (py:(0<y)%Z) (pz:(0<U)%Z) (pw:(0<w)%Z)
    (a:(X<=x)%Z) (b:(y<=Y)%Z) (c:(U<=z)%Z) (d:(w<=W)%Z)
    (pos:(0<X*U-Y*W)%Z) :
    (0 < x*z-y*w /\ 0 < x*w+y*z /\
    (X*U-Y*W)*(x*w+y*z) <= (X*W+Y*U)*(x*z-y*w))%Z.
Proof.
  split. nia. split. nia.
  assert (id:((X*W+Y*U)*(x*z-y*w)-(X*U-Y*W)*(x*w+y*z)=
     (Y*x-X*y)*(U*z+W*w)+(W*z-U*w)*(X*x+Y*y))%Z) by ring.
  pose proof (Z.mul_nonneg_nonneg (Y*x-X*y) (U*z+W*w) ltac:(nia) ltac:(nia)).
  pose proof (Z.mul_nonneg_nonneg (W*z-U*w) (X*x+Y*y) ltac:(nia) ltac:(nia)).
  lia.
Qed.

Lemma transfer (a b g h x y z w N K:Z)
    (first:(b*x= -(a*y))%Z) (second:(h*z=g*w)%Z)
    (p:(0<a*g+b*h)%Z) (p':(0<x*z-y*w)%Z) (d:(0<x*w+y*z)%Z)
    (le:(K*(x*w+y*z) <= N*(x*z-y*w))%Z) :
    (K*Z.abs (a*h-b*g) <= N*(a*g+b*h))%Z.
Proof.
  assert (eq:((a*h-b*g)*(x*z-y*w)=(a*g+b*h)*(x*w+y*z))%Z).
  { assert (id:((a*h-b*g)*(x*z-y*w)-(a*g+b*h)*(x*w+y*z)=
       (a*x-b*y)*(h*z-g*w)-(g*z+h*w)*(b*x+a*y))%Z) by ring.
    rewrite second,first,Z.sub_diag,Z.add_opp_diag_l,!Z.mul_0_r in id. lia. }
  assert (pos:(0<a*h-b*g)%Z).
  { apply (proj2 (Z.mul_lt_mono_pos_r _ _ _ p')). rewrite Z.mul_0_l,eq. exact (Z.mul_pos_pos _ _ p d). }
  rewrite Z.abs_eq by lia. apply (proj2 (Z.mul_le_mono_pos_r _ _ _ p')).
  rewrite <- Z.mul_assoc,eq.
  replace (K*((a*g+b*h)*(x*w+y*z)))%Z with ((a*g+b*h)*(K*(x*w+y*z)))%Z by ring.
  replace (N*(a*g+b*h)*(x*z-y*w))%Z with ((a*g+b*h)*(N*(x*z-y*w)))%Z by ring.
  apply Z.mul_le_mono_nonneg_l;lia.
Qed.

Lemma local_bound (d e:nat) (c a b:Spot) (dom:Domain (castZ d) (castZ e))
    (pattern:Pattern d e c a b) (pos:ltZ zz (Product c a b)) :
    InsideCurve (castZ d) (castZ e) c a b.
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
  destruct (rectangle _ _ _ _ _ _ _ _ u v j k f i l m g) as [p1 [p2 cmp]].
  exact (transfer _ _ _ _ _ _ _ _ _ _ first second pos p1 p2 cmp).
Qed.

Lemma below_gate (N K P D:Z) (pk:(0<K)%Z) (pr:(9*K<5*N)%Z)
    (pp:(0<P)%Z) (sm:~(9*P<=5*D)%Z) : (K*D<N*P)%Z.
Proof.
  assert (l:(K*(5*D)<K*(9*P))%Z) by nia.
  assert (r:((9*K)*P<(5*N)*P)%Z) by nia. nia.
Qed.

Theorem bound_law : BoundLaw.
Proof.
  intros d e c a b fit.
  pose proof (width_range_law _ _ _ _ _ fit) as dom.
  pose proof (positive_law _ _ _ _ _ fit) as pos.
  destruct (Z_le_dec (nine * Product c a b) (five * mag (Area c a b))) as [h|h].
  - destruct (orientation_law _ _ _ _ _ fit h) as [r|r].
    + exact (local_bound _ _ _ _ _ dom r pos).
    + destruct (FiveCorners.swap c a b) as [p v].
      pose proof (local_bound _ _ _ _ _ dom r ltac:(rewrite p;exact pos)) as le.
      unfold InsideCurve in le. now rewrite p,v in le.
  - destruct (shape_law _ _ dom) as [pk pr].
    exact (Z.lt_le_incl _ _ (below_gate _ _ _ _ pk pr pos h)).
Qed.

Theorem unique_law : UniqueLaw.
Proof.
  intros d e c a b m h eq.
  assert (fit:FieldFit d e c a b) by exact (ex_intro _ m h).
  destruct (shape_law _ _ (width_range_law _ _ _ _ _ fit)) as [pk pr].
  destruct (Z_le_dec (nine * Product c a b) (five * mag (Area c a b))) as [good|bad].
  - exact (roster_law _ _ _ _ _ _ h good).
  - pose proof (below_gate _ _ _ _ pk pr (positive_law _ _ _ _ _ fit) bad) as l.
    exact (False_rect _ (Z.lt_neq _ _ l eq)).
Qed.
