From Stdlib Require Import Arith Bool List ZArith Lia.
Import ListNotations.
Require Import SunflowerGaps OneBend Frames Shelter ThreeOnOne.
Local Open Scope Z_scope.

Definition Slide : Zed -> Zed -> Zed -> Spot -> Spot :=
fun h i j x => Nudge (Stretch h x) i j
.

Definition CutX : Spot -> Spot -> Spot -> Zed :=
fun a b p => negZ (mulZ (Area a b p) (Unit (Ydiff a b)))
.

Definition CutY : Spot -> Spot -> Spot -> Zed :=
fun a b p => mulZ (Area a b p) (Unit (Xdiff a b))
.

Definition Across : nat -> Spot -> Spot -> Spot -> Prop :=
fun w a b p => leZ (Area a b p) (mulZ (castZ w) (Length1 a b))
.

Definition ExistsEdge : nat -> Spot -> Spot -> Spot -> Spot -> Prop :=
fun w a b c p => either (Across w a b p) (either (Across w b c p) (Across w c a p))
.

Definition OffsetLaw : Prop :=
allN (fun w => allN (fun d0 => allZ (fun i => allZ (fun j => allP (fun p => imp (leZ (mag (double i)) (castZ (prod w d0))) (imp (leZ (mag (double j)) (castZ (prod w d0)))
   (Cell w d0 p (Slide (castZ d0) i j p))))))))
.

Definition StraightLaw : Prop :=
allZ (fun h => allZ (fun i => allZ (fun j => allP (fun a => allP (fun b => allP (fun p => imp (eqZ h (double (Length1 a b))) (imp (eqZ i (CutX a b p)) (imp (eqZ j (CutY a b p))
  (Flat (Slide h i j a) (Slide h i j b) (Slide h (negZ i) (negZ j) p))))))))))
.

Definition TouchLaw : Prop :=
allN (fun w => allP (fun a => allP (fun b => allP (fun p => imp (Far w a b p) (BoxThree w a b p)))))
.

Definition ExitLaw : Prop :=
allN (fun w => allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (ltZ zz (Area a b p)) (imp (Across w a b p) (Quad w a b c p)))))))
.

Definition ThresholdLaw : Prop :=
allN (fun w => allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (Strict a b c p) (iffP (Quad w a b c p) (ExistsEdge w a b c p)))))))
.

Theorem offset_law : OffsetLaw.
Proof.
 intros w d i j p f g. unfold Cell,Slide,Nudge,Stretch,Within,both,leZ,mag,double,subZ,mulZ,castZ,prod,pt,addZ,xx,yy in *.
 cbn [fst snd]. split;lia.
Qed.

Theorem straight_law : StraightLaw.
Proof.
 intros h i j a b p x y z.
 assert (k:Xdiff a b*Unit (Xdiff a b)=mag (Xdiff a b)) by exact (proj1 (unit_law _)).
 assert (l:Ydiff a b*Unit (Ydiff a b)=mag (Ydiff a b)) by exact (proj1 (unit_law _)).
 assert (tilt:Xdiff a b*j-Ydiff a b*i=Area a b p*Length1 a b).
 { unfold eqZ,CutX,CutY,negZ,mulZ in y,z. unfold Length1,Norm,addZ.
   rewrite <-k,<-l,y,z. unfold Zed. ring. }
 assert (e:Area (Slide h i j a) (Slide h i j b) (Slide h (-i) (-j) p)=
     h*(h*Area a b p-2*(Xdiff a b*j-Ydiff a b*i))).
 { unfold Slide,Area,Nudge,Stretch,Xdiff,Ydiff,xx,yy,pt,addZ,subZ,mulZ. cbn [fst snd]. unfold Zed. ring. }
 change (h=Length1 a b+Length1 a b) in x. unfold Flat,eqZ,zz,negZ.
 rewrite e,tilt,x. unfold Zed. ring.
Qed.

Theorem touch_law : TouchLaw.
Proof.
 intros w a b p [len [lo cap]].
 set (d:=Z.to_nat (double (Length1 a b))).
 set (i:=CutX a b p). set (j:=CutY a b p).
 change (0<Length1 a b) in len.
 assert (e:Z.of_nat d=double (Length1 a b)) by (unfold d;apply Z2Nat.id;unfold double;lia).
 assert (pos:positive d) by (unfold positive;unfold double in e;lia).
 change (0<=Area a b p)in lo. change (Area a b p<=Z.of_nat w*Length1 a b)in cap.
 assert (bound:forall s v,s=Area a b p*Unit v \/ s= -(Area a b p*Unit v)->
         mag (double s)<=castZ (prod w d)).
 { intros s v alt. unfold prod,castZ,mag,double. rewrite Nat2Z.inj_mul,e. unfold double.
   destruct (proj2 (unit_law v))as [g|g];unfold eqZ,negZ,castZ,yesN in g;
    rewrite g in alt;destruct alt as [-> | ->];nia. }
 assert (x:mag (double i)<=castZ (prod w d)) by
   (apply (bound _ (Ydiff a b));right;reflexivity).
 assert (y:mag (double j)<=castZ (prod w d)) by
   (apply (bound _ (Xdiff a b));left;reflexivity).
 assert (flip:forall q,mag (double (-q))=mag (double q))by(intro q;unfold mag,double;lia).
 exists d,(Slide (Z.of_nat d) i j a),(Slide (Z.of_nat d) i j b),(Slide (Z.of_nat d) (-i) (-j) p).
 split;[exact pos|]. split;[exact (offset_law _ _ _ _ _ x y)|].
 split;[exact (offset_law _ _ _ _ _ x y)|]. split.
 - apply offset_law;unfold leZ;rewrite flip;assumption.
 - exact (straight_law _ _ _ _ _ _ e eq_refl eq_refl).
Qed.

Theorem exit_law : ExitLaw.
Proof.
 intros w a b c p h r.
 assert (e:0<Length1 a b).
 { change (0<Area a b p) in h. unfold Length1,Norm,addZ,mag.
   unfold Area,subZ,mulZ in h. destruct (Z.eq_dec (Xdiff a b) 0)as [x|x];[|lia].
   destruct (Z.eq_dec (Ydiff a b) 0)as [y|y];[rewrite x,y in h;lia|lia]. }
 apply repeat_law. apply aligned_law. apply touch_law. split;[exact e|].
 split;[unfold leZ,zz;change (0<Area a b p) in h;lia|exact r].
Qed.

Theorem threshold_law : ThresholdLaw.
Proof.
 intros w a b c p [f [g h]]. split.
 - intro q. destruct (Z.le_gt_cases (Area a b p) (Z.of_nat w*Length1 a b))as [x|x];[left;exact x|].
   destruct (Z.le_gt_cases (Area b c p) (Z.of_nat w*Length1 b c))as [y|y];[right;left;exact y|].
   destruct (Z.le_gt_cases (Area c a p) (Z.of_nat w*Length1 c a))as [z|z];[right;right;exact z|].
   exfalso. apply (no_law w a b c p);[unfold Deep,Lost,both,ltZ,mulZ,castZ;lia|exact q].
 - intros [x|[x|x]].
   + exact (exit_law _ _ _ _ _ f x).
   + exact (proj2 (rotate_law _ _ _ _ _) (exit_law _ _ _ _ _ g x)).
   + exact (proj1 (rotate_law w c a b p) (exit_law _ _ _ _ _ h x)).
Qed.
