From Stdlib Require Import Arith Bool List ZArith Lia.
Import ListNotations.
Require Import SunflowerGaps OneBend Frames Shelter ThreeOnOne Threshold.
Local Open Scope Z_scope.

Definition Ray : Zed -> Zed -> Spot -> Spot -> Spot -> Prop :=
fun h i o a b => both (ltZ zz h) (both (leZ zz i)
  (both (eqZ (mulZ h (Xdiff a o)) (mulZ i (Xdiff b a)))
        (eqZ (mulZ h (Ydiff a o)) (mulZ i (Ydiff b a)))))
.

Definition FarPoint : Zed -> Zed -> Spot -> Spot -> Spot :=
fun h i a b => pt (addZ (mulZ h (xx a)) (mulZ i (Xdiff b a)))
 (addZ (mulZ h (yy a)) (mulZ i (Ydiff b a)))
.

Definition Pos : Spot -> Spot -> Spot -> Prop :=
fun a b c => ltZ zz (Area a b c)
.

Definition Around : Spot -> Spot -> Spot -> Spot -> Prop :=
fun a b c p => both (Pos a b c) (both (Pos a b p)
  (both (Pos c p a) (Pos c p b)))
.

Definition Diamond : Spot -> Spot -> Spot -> Spot -> Prop :=
fun a b c p => both (eqZ (addZ (xx a) (xx c)) (addZ (xx b) (xx p)))
   (eqZ (addZ (yy a) (yy c)) (addZ (yy b) (yy p)))
.

Definition RayLaw : Prop :=
allZ (fun h => allZ (fun i => allP (fun o => allP (fun a => allP (fun b => imp (Ray h i o a b) (Segment o b a))))))
.

Definition PairLaw : Prop :=
allZ (fun h => allZ (fun i => allZ (fun j => allZ (fun l => allP (fun o => allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (Ray h i o a b) (imp (Ray j l o c p) (Arms a b c p)))))))))))
.

Definition PivotLaw : Prop :=
allZ (fun h => allZ (fun i => allP (fun a => allP (fun b => imp (ltZ zz h) (imp (leZ zz i)
 (Ray h i (FarPoint h i a b) (Stretch h a) (Stretch h b)))))))
.

Definition EdgesLaw : Prop :=
allN (fun w => allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (Around a b c p)
  (imp (ltZ (Area a b p) (Area a b c)) (Quad w a b c p)))))))
.

Definition SupportLaw : Prop :=
allN (fun w => allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (Around a b c p)
  (imp (deny (eqZ (Area a b c) (Area a b p))) (Quad w a b c p)))))))
.

Lemma bound_along h i o a b (pos:0<h) (nn:0<=i) (e:h*(o-a)=i*(a-b)) :
    inRange o b a.
Proof. unfold inRange. destruct (Z.le_gt_cases b a);nia. Qed.

Theorem ray_law : RayLaw.
Proof.
 intros h i o a b [pos [nn [x y]]]. unfold eqZ,mulZ,Xdiff,Ydiff,subZ in x,y.
 split.
 - apply move_dot. assert (e:h*Area o b a=0).
   { pose proof (f_equal (fun z=>z*(yy a-yy b)) x)as f.
     pose proof (f_equal (fun z=>z*(xx a-xx b)) y)as g. cbn beta in f,g.
     unfold Area,Xdiff,Ydiff,mulZ,subZ. nia. }
   change (0<h) in pos. nia.
 - split;[exact (bound_along _ _ _ _ _ pos nn x)|exact (bound_along _ _ _ _ _ pos nn y)].
Qed.

Lemma ray_segment h i o a b (e:Ray h i o a b):
    exists t, Arm o t /\ Segment o t a /\ Segment o t b.
Proof.
  pose proof (ray_law _ _ _ _ _ e) as u.
  destruct (spotEq o b)as [g|g].
  - subst b. destruct (endpoints o a) as [t [f [l r]]]. exists t. auto.
  - exists b. split;[apply peg;exact g|]. split;[exact u|apply ends].
Qed.

Theorem pair_law : PairLaw.
Proof.
  intros h i j l o a b c p x y.
  destruct (ray_segment _ _ _ _ _ x) as [r [hr [f g]]].
  destruct (ray_segment _ _ _ _ _ y) as [s [hs [k u]]].
  exists o,r,s. split;[exact hr|]. split;[exact hs|]. split;[now left|].
  split;[now left|]. split;now right.
Qed.

Theorem pivot_law : PivotLaw.
Proof.
 intros h i a b pos nn. split;[exact pos|]. split;[exact nn|].
 unfold eqZ,FarPoint,Stretch,Xdiff,Ydiff,xx,yy,pt,addZ,subZ,mulZ,both,Zed.
 cbn [fst snd]. split;ring.
Qed.

Lemma flip_area a b c : Area a b c= -Area b a c.
Proof. unfold Area,Xdiff,Ydiff,subZ,mulZ,Zed. ring. Qed.

Lemma opposite a b c p : Area a b c - Area a b p=Area c p b-Area c p a.
Proof. unfold Area,Xdiff,Ydiff,subZ,mulZ,Zed. ring. Qed.

Lemma crosspoint a b c p h (e:h=Area a b c-Area a b p):
    FarPoint h (Area c p a) a b=FarPoint h (Area a b p) p c.
Proof. rewrite e. unfold FarPoint,Area,Xdiff,Ydiff,pt,xx,yy,mulZ,subZ,addZ,Zed.
  cbn [fst snd]. f_equal;ring. Qed.

Theorem edges_law : EdgesLaw.
Proof.
 intros w a b c p [_ [g [t _]]] lt.
 set (d:=Z.to_nat (Area a b c-Area a b p)).
 change (Area a b p<Area a b c) in lt.
 assert (e:Z.of_nat d=Area a b c-Area a b p) by (unfold d;apply Z2Nat.id;lia).
 assert (pos:positive d) by (unfold positive;lia).
 unfold Pos,ltZ,zz in *. pose proof (pivot_law (Z.of_nat d) (Area c p a) a b ltac:(unfold ltZ,zz;lia) ltac:(unfold leZ,zz;lia))as f.
 pose proof (pivot_law (Z.of_nat d) (Area a b p) p c ltac:(unfold ltZ,zz;lia) ltac:(unfold leZ,zz;lia)) as r.
 rewrite <-(crosspoint _ _ _ _ _ e) in r.
 apply repeat_law. apply (proj2 (capture_law _ _ _ _ _)).
 exists d,(Stretch (Z.of_nat d) a),(Stretch (Z.of_nat d) b),(Stretch (Z.of_nat d) p),(Stretch (Z.of_nat d) c).
 split;[exact pos|]. split;[apply in_cell|]. split;[apply in_cell|].
 split;[apply in_cell|]. split;[apply in_cell|]. exact (pair_law _ _ _ _ _ _ _ _ _ f r).
Qed.

Theorem support_law : SupportLaw.
Proof.
 intros w a b c p h ne. change (Area a b c<>Area a b p)in ne.
 destruct (Z.lt_ge_cases (Area a b p) (Area a b c))as [l|l];[exact (edges_law _ _ _ _ _ h l)|].
 assert (e:Area c p b<Area c p a) by (pose proof (opposite a b c p);lia).
 assert (g:Around c p a b)by(unfold Around,both in *;tauto).
 exact (proj1 (cycle_law _ _ _ _ _) (proj1 (cycle_law _ _ _ _ _) (edges_law w c p a b g e))).
Qed.
