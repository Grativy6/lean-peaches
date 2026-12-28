From Stdlib Require Import Arith Bool List ZArith Lia.
Import ListNotations.
Require Import SunflowerGaps OneBend Frames Shelter.
Local Open Scope Z_scope.

Definition Flat : Spot -> Spot -> Spot -> Prop :=
fun a b p => eqZ (Area a b p) zz
.

Definition Far : nat -> Spot -> Spot -> Spot -> Prop :=
fun w a b p => both (ltZ zz (Length1 a b))
  (both (leZ zz (Area a b p)) (leZ (Area a b p) (mulZ (castZ w) (Length1 a b))))
.

Definition BoxThree : nat -> Spot -> Spot -> Spot -> Prop :=
fun w a b p => someN (fun d0 =>
 someP (fun x => someP (fun y => someP (fun z => both (positive d0)
   (both (Cell w d0 a x) (both (Cell w d0 b y) (both (Cell w d0 p z) (Flat x y z))))))))
.

Definition BetweenLaw : Prop :=
allP (fun a => allP (fun b => allP (fun c => imp (Flat a b c) (imp (inRange (xx a) (xx b) (xx c)) (imp (deny (eqZ (xx a) (xx b))) (Segment a b c))))))
.

Definition ThreeLaw : Prop :=
allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (Flat a b c) (Arms a b c p)))))
.

Definition AlignedLaw : Prop :=
allN (fun w => allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (BoxThree w a b c) (Quad w a b c p))))))
.

Definition CollinearLaw : Prop :=
allN (fun w => allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (Flat a b c) (Quad w a b c p))))))
.

Definition RepeatLaw : Prop :=
allN (fun w => allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (Quad w a b c p) (Quad w a b p c))))))
.

Lemma move_dot a b c :
    OnLine (Ydiff a b) (negZ (Xdiff a b)) a c <-> Area a b c=0.
Proof. unfold OnLine,Dot,Area,eqZ,Ydiff,Xdiff,negZ,addZ,subZ,mulZ. nia. Qed.

Lemma keep_between x y z a b c (ne:x<>y) (run:inRange x y z)
    (e:(y-x)*(c-a)=(z-x)*(b-a)) : inRange a b c.
Proof.
  assert (f:(y-x)*(c-b)=(z-y)*(b-a)) by nia.
  unfold inRange in *. destruct run as [[l r]|[l r]];nia.
Qed.

Theorem between_law : BetweenLaw.
Proof.
  intros a b c h hx ne. split;[apply move_dot;exact h|].
  split;[exact hx|]. eapply keep_between;[exact ne|exact hx|].
  unfold Flat,eqZ,Area,zz,Xdiff,Ydiff,mulZ,subZ in h. nia.
Qed.

Lemma peg a b (ne:a<>b) : Arm a b.
Proof.
  destruct a as [i j], b as [x y]. intro h.
  unfold eqZ,Norm,mag,zz,addZ,Ydiff,Xdiff,subZ,negZ,xx,yy in h. cbn [fst snd]in h.
  apply ne. f_equal;lia.
Qed.

Lemma starts a b : Segment a b a.
Proof. unfold Segment,OnLine,both,eqZ,inRange. split;[reflexivity|lia]. Qed.

Lemma ends a b : Segment a b b.
Proof. split;[apply move_dot;unfold Area,Xdiff,Ydiff,mulZ,subZ;nia|unfold both,inRange;lia]. Qed.

Lemma mid a b c (h:Flat a b c) (x:inRange (xx a) (xx b) (xx c))
 (p:xx a<>xx b \/ inRange (yy a) (yy b) (yy c)) d : Arms a b c d.
Proof.
  destruct (endpoints a d)as [s [hs [_ hd]]].
  destruct (spotEq a b)as [g|g].
  - subst b. destruct (endpoints a c)as [r [hr [ha hc]]]. exists a,r,s.
    split;[exact hr|]. split;[exact hs|]. split;[left;exact ha|]. split;[left;exact ha|].
    split;[left;exact hc|right;exact hd].
  - assert (t:Segment a b c).
    { destruct p as [q|q];[exact (between_law _ _ _ h x q)|].
      split;[apply move_dot;exact h|]. now split. }
    exists a,b,s. split;[apply peg;exact g|]. split;[exact hs|].
    split;[left;apply starts|]. split;[left;apply ends|].
    split;[left;exact t|right;exact hd].
Qed.

Lemma rotate_arms a b c p (h:Arms a b c p) : Arms c a b p.
Proof. destruct h as [o [r [s [f [g [l [m [n k]]]]]]]]. exists o,r,s.
  split;[exact f|]. split;[exact g|]. split;[exact n|]. split;[exact l|]. split;assumption. Qed.

Lemma rotate_area a b c : Area a b c=Area b c a.
Proof. unfold Area,Xdiff,Ydiff,mulZ,subZ,Zed. ring. Qed.

Theorem three_law : ThreeLaw.
Proof.
 intros a b c d h.
 assert (f:Flat b c a)by exact (eq_trans (eq_sym (rotate_area a b c)) h).
 assert (g:Flat c a b)by exact (eq_trans (eq_sym (rotate_area b c a)) f).
 assert (median:
   (inRange (xx a) (xx b) (xx c) /\ (xx a<>xx b \/ inRange (yy a) (yy b) (yy c))) \/
   (inRange (xx b) (xx c) (xx a) /\ (xx b<>xx c \/ inRange (yy b) (yy c) (yy a))) \/
   (inRange (xx c) (xx a) (xx b) /\ (xx c<>xx a \/ inRange (yy c) (yy a) (yy b)))) by (unfold inRange;lia).
 destruct median as [[l r]|[[l r]|[l r]]].
 - exact (mid _ _ _ h l r d).
 - exact (rotate_arms _ _ _ _ (mid _ _ _ f l r d)).
 - exact (rotate_arms _ _ _ _ (rotate_arms _ _ _ _ (mid _ _ _ g l r d))).
Qed.

Theorem aligned_law : AlignedLaw.
Proof.
 intros w a b c p [d [x [y [z [n [f [g [h e]]]]]]]].
 apply (proj2 (capture_law _ _ _ _ _)). exists d,x,y,z,(Stretch (Z.of_nat d) p).
 split;[exact n|]. split;[exact f|]. split;[exact g|]. split;[exact h|].
 split;[apply in_cell|]. apply three_law;exact e.
Qed.

Theorem collinear_law : CollinearLaw.
Proof. intros w a b c p h. apply center_law. now apply three_law. Qed.

Theorem repeat_law : RepeatLaw.
Proof. intros w a b c p h.
 apply (proj1 (cycle_law w c a b p)), (proj1 (cycle_law w p c a b)).
 apply (proj1 (swap_law _ _ _ _ _)), (proj1 (cycle_law _ _ _ _ _)), (proj1 (cycle_law _ _ _ _ _)).
 exact h. Qed.
