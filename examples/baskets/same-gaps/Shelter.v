From Stdlib Require Import Arith Bool List ZArith Lia.
Import ListNotations.
Require Import SunflowerGaps OneBend Frames.
Local Open Scope Z_scope.

Definition Unit : Zed -> Zed :=
fun u => subZ (castZ (chooseN (smaller u zz) noneN two)) (castZ yesN)
.

Definition Nudge : Spot -> Zed -> Zed -> Spot :=
fun p i j => pt (addZ (xx p) i) (addZ (yy p) j)
.

Definition Shadow : nat -> Zed -> Zed -> Spot -> Spot :=
fun w u v p => Nudge p (negZ (mulZ (castZ w) (Unit u))) (negZ (mulZ (castZ w) (Unit v)))
.

Definition Strict : Spot -> Spot -> Spot -> Spot -> Prop :=
fun a b c z => both (ltZ zz (Area a b z))
  (both (ltZ zz (Area b c z)) (ltZ zz (Area c a z)))
.

Definition UnitLaw : Prop :=
allZ (fun u => both (eqZ (mulZ u (Unit u)) (mag u)) (either (eqZ (Unit u) (castZ yesN)) (eqZ (Unit u) (negZ (castZ yesN)))))
.

Definition ShadowLaw : Prop :=
allN (fun w => allZ (fun u => allZ (fun v => allP (fun p => allP (fun q => iffP (LowerEdge w u v p q) (leZ (Dot u v (Shadow w u v p)) (Dot u v q)))))))
.

Definition MoveLaw : Prop :=
allN (fun w => allZ (fun u => allZ (fun v => allP (fun a => allP (fun b => allP (fun p => imp (Lost w a b p) (ltZ zz (Area a b (Shadow w u v p)))))))))
.

Definition BalanceLaw : Prop :=
allP (fun a => allP (fun b => allP (fun c => allP (fun p => allZ (fun u => allZ (fun v => imp (Strict a b c p) (imp (leZ (Dot u v p) (Dot u v a))
 (imp (leZ (Dot u v p) (Dot u v b)) (imp (leZ (Dot u v p) (Dot u v c)) (deny (Proper u v)))))))))))
.

Definition NoLaw : Prop :=
allN (fun w => allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (Deep w a b c p) (deny (Quad w a b c p)))))))
.

Theorem unit_law : UnitLaw.
Proof.
 intros u. unfold Unit,chooseN,smaller,eqZ,both,either,subZ,mulZ,castZ,yesN,noneN,two,zz,negZ,mag.
 destruct (u<=?0)eqn:h;[apply Z.leb_le in h|apply Z.leb_gt in h];lia.
Qed.

Theorem shadow_law : ShadowLaw.
Proof.
 intros w u v p q.
 assert (hx:u*Unit u=mag u)by exact (proj1 (unit_law u)).
 assert (hy:v*Unit v=mag v)by exact (proj1 (unit_law v)).
 assert (rule:Dot u v (Shadow w u v p)=Dot u v p-Z.of_nat w*Norm u v).
 { unfold Shadow,Nudge,pt,Dot,Norm,xx,yy,addZ,mulZ,negZ,castZ. cbn [fst snd].
   rewrite <-hx,<-hy. unfold Zed;ring. }
 unfold LowerEdge,leZ,iffP,addZ,mulZ,castZ. rewrite rule. lia.
Qed.

Lemma project (w:nat) (u r:Zed): u*(-Z.of_nat w*Unit r)<=Z.of_nat w*mag u.
Proof.
 destruct (proj2 (unit_law r))as [h|h];unfold eqZ,negZ,castZ,yesN in h;
  rewrite h;unfold mag;zify;nia.
Qed.

Theorem move_law : MoveLaw.
Proof.
 intros w u v a b p h.
 assert (formula:Area a b (Shadow w u v p)=Area a b p+
      Xdiff a b*(-Z.of_nat w*Unit v)+(-Ydiff a b)*(-Z.of_nat w*Unit u)).
 { unfold Area,Shadow,Nudge,pt,Xdiff,Ydiff,xx,yy,addZ,subZ,mulZ,negZ,castZ.
   cbn [fst snd]. unfold Zed;ring. }
 pose proof (project w (-Xdiff a b) v)as lo. pose proof (project w (Ydiff a b) u) as hi.
 unfold mag in lo. rewrite Z.abs_opp in lo.
 unfold Lost,ltZ,zz,mulZ,Length1,Norm,addZ,mag,castZ in *. rewrite formula. nia.
Qed.

Lemma zero_sum (x y z i j k:Zed)
    (a:0<x) (b:0<y) (c:0<z) (f:0<=i) (g:0<=j) (h:0<=k)
    (s:x*i+y*j+z*k=0): i=0 /\ j=0 /\ k=0.
Proof. nia. Qed.

Lemma sum_area (a b c p:Spot): Area a b p+Area b c p+Area c a p=Area a b c.
Proof. unfold Area,Xdiff,Ydiff,mulZ,subZ. unfold Zed;ring. Qed.

Lemma regular u v a b c (e:Dot u v a=Dot u v b) (f:Dot u v a=Dot u v c)
    (n:Area a b c<>0) : u=0 /\ v=0.
Proof.
 assert (x:u*Area a b c=(Dot u v b-Dot u v a)*Ydiff a c-(Dot u v c-Dot u v a)*Ydiff a b)
    by (unfold Dot,Area,Xdiff,Ydiff,mulZ,subZ,addZ;unfold Zed;ring).
 assert (y:v*Area a b c=Xdiff a b*(Dot u v c-Dot u v a)-Xdiff a c*(Dot u v b-Dot u v a))
    by (unfold Dot,Area,Xdiff,Ydiff,mulZ,subZ,addZ;unfold Zed;ring).
 rewrite <-e,<-f in x,y. nia.
Qed.

Theorem balance_law : BalanceLaw.
Proof.
 intros a b c p u v [s [t r]] f g h proper.
 assert (z:Area a b p*(Dot u v c-Dot u v p)+Area b c p*(Dot u v a-Dot u v p)+
      Area c a p*(Dot u v b-Dot u v p)=0)by (unfold Area,Xdiff,Ydiff,Dot,addZ,subZ,mulZ;unfold Zed;ring).
 unfold leZ,ltZ,zz in *.
 destruct (zero_sum _ _ _ (Dot u v c-Dot u v p) (Dot u v a-Dot u v p) (Dot u v b-Dot u v p) s t r ltac:(lia) ltac:(lia) ltac:(lia) z)as [x [y zz']].
 pose proof (sum_area a b c p).
 destruct (regular u v a b c ltac:(lia) ltac:(lia) ltac:(lia))as [l k].
 apply proper. rewrite l,k. reflexivity.
Qed.

Theorem no_law : NoLaw.
Proof.
 intros w a b c p [x [y z]] [m [g f]].
 destruct (proj1 (seeing_law _ _ _ _ _) f)as [i [j [k l]]].
 destruct (edge_law w m p g l)as [u [v [ok e]]].
 apply (balance_law a b c (Shadow w u v p) u v);[| | | |exact ok].
 - split;[exact (move_law w u v _ _ _ x)|]. split;[exact (move_law w u v _ _ _ y)|exact (move_law w u v _ _ _ z)].
 - exact (proj1 (shadow_law _ _ _ _ _) (e _ i)).
 - exact (proj1 (shadow_law _ _ _ _ _) (e _ j)).
 - exact (proj1 (shadow_law _ _ _ _ _) (e _ k)).
Qed.
