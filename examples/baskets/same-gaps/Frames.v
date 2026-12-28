From Stdlib Require Import Arith Bool List ZArith Lia.
Import ListNotations.
Require Import SunflowerGaps OneBend.
Local Open Scope Z_scope.

Definition chooseN (c:bool) (a b:nat) := if c then a else b.
Definition pt (x y:Zed) : Spot := (x,y).
Definition ltZ (a b:Zed) := a<b.
Definition four (a b c p:Spot) : Field := [a;b;c;p].

Definition Quad : nat -> Spot -> Spot -> Spot -> Spot -> Prop :=
fun w a b c p => FitsAll w (four a b c p)
.

Definition Seen : Mask -> Spot -> Spot -> Spot -> Spot -> Prop :=
fun m a b c p => both (yes (m a)) (both (yes (m b)) (both (yes (m c)) (yes (m p))))
.

Definition Stretch : Zed -> Spot -> Spot :=
fun h a => pt (mulZ h (xx a)) (mulZ h (yy a))
.

Definition Arms : Spot -> Spot -> Spot -> Spot -> Prop :=
fun a b c p => someP (fun o => someP (fun r => someP (fun s =>
  both (Arm o r) (both (Arm o s)
    (both (either (Segment o r a) (Segment o s a))
      (both (either (Segment o r b) (Segment o s b))
        (both (either (Segment o r c) (Segment o s c))
              (either (Segment o r p) (Segment o s p)))))))))
.

Definition Capture : nat -> Spot -> Spot -> Spot -> Spot -> Prop :=
fun w a b c p => someN (fun d0 =>
 someP (fun e => someP (fun f => someP (fun g => someP (fun j =>
  both (positive d0) (both (Cell w d0 a e) (both (Cell w d0 b f)
   (both (Cell w d0 c g) (both (Cell w d0 p j) (Arms e f g j))))))))))
.

Definition Length1 : Spot -> Spot -> Zed :=
fun a b => Norm (Xdiff a b) (Ydiff a b)
.

Definition Lost : nat -> Spot -> Spot -> Spot -> Prop :=
fun w a b p => ltZ (mulZ (castZ w) (Length1 a b)) (Area a b p)
.

Definition Deep : nat -> Spot -> Spot -> Spot -> Spot -> Prop :=
fun w a b c p => both (Lost w a b p) (both (Lost w b c p) (Lost w c a p))
.

Definition SeeingLaw : Prop :=
allM (fun m => allP (fun a => allP (fun b => allP (fun c => allP (fun p => iffP (Admits m (four a b c p)) (Seen m a b c p))))))
.

Definition CaptureLaw : Prop :=
allN (fun w => allP (fun a => allP (fun b => allP (fun c => allP (fun p => iffP (Quad w a b c p) (Capture w a b c p))))))
.

Definition RotateLaw : Prop :=
allN (fun w => allP (fun a => allP (fun b => allP (fun c => allP (fun p => iffP (Quad w a b c p) (Quad w b c a p))))))
.

Definition SwapLaw : Prop :=
allN (fun w => allP (fun a => allP (fun b => allP (fun c => allP (fun p => iffP (Quad w a b c p) (Quad w b a c p))))))
.

Definition CycleLaw : Prop :=
allN (fun w => allP (fun a => allP (fun b => allP (fun c => allP (fun p => iffP (Quad w a b c p) (Quad w b c p a))))))
.

Definition CenterLaw : Prop :=
allN (fun w => allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (Arms a b c p) (Quad w a b c p))))))
.

Definition ZeroLaw : Prop :=
allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (Quad noneN a b c p) (someN (fun d0 => both (positive d0) (Arms (Stretch (castZ d0) a) (Stretch (castZ d0) b) (Stretch (castZ d0) c) (Stretch (castZ d0) p))))))))
.

Theorem seeing_law : SeeingLaw.
Proof.
  intros m a b c p. unfold Admits,every,yes,four,Seen,both,iffP. cbn [forallb].
  rewrite !andb_true_iff. tauto.
Qed.

Theorem capture_law : CaptureLaw.
Proof.
  intros w a b c p. split.
  - intros [m [[d [o [r [s [pos [x [y cover]]]]]]] ad]].
    destruct (proj1 (seeing_law _ _ _ _ _) ad)as [i [j [k l]]].
    destruct (cover _ i)as [a' [fa ga]]. destruct (cover _ j)as [b' [fb gb]].
    destruct (cover _ k)as [c' [fc gc]]. destruct (cover _ l)as [p' [fp gp]].
    exists d,a',b',c',p'. split;[exact pos|]. split;[exact fa|]. split;[exact fb|].
    split;[exact fc|]. split;[exact fp|]. exists o,r,s.
    split;[exact x|]. split;[exact y|]. split;[exact ga|]. split;[exact gb|]. split;assumption.
  - intros [d [e [f [g [j [pos [fa [fb [fc [fp [o [r [s [x [y [ga [gb [gc gp]]]]]]]]]]]]]]]]]].
    exists (inMask (four a b c p)). split.
    + exists d,o,r,s. split;[exact pos|]. split;[exact x|]. split;[exact y|].
      intros z h. unfold yes,inMask in h. destruct (in_dec spotEq z (four a b c p))as [mem|mem];[|discriminate].
      destruct mem as [<- | [<- | [<- | [<- | []]]]].
      * exists e. split;assumption.
      * exists f. split;assumption.
      * exists g. split;assumption.
      * exists j. split;assumption.
    + apply (proj2 (support_law _ _)). intros z hz. unfold yes,inMask.
      destruct (in_dec spotEq z (four a b c p));[reflexivity|contradiction].
Qed.

Theorem rotate_law : RotateLaw.
Proof.
  intros w a b c p. split;intros [m [h g]];exists m;split;try exact h;
  apply (proj2 (seeing_law _ _ _ _ _));apply (proj1 (seeing_law _ _ _ _ _))in g;
  unfold Seen,both in *;tauto.
Qed.

Theorem swap_law : SwapLaw.
Proof.
  intros w a b c p. split;intros [m [h g]];exists m;split;try exact h;
  apply (proj2 (seeing_law _ _ _ _ _));apply (proj1 (seeing_law _ _ _ _ _))in g;
  unfold Seen,both in *;tauto.
Qed.

Theorem cycle_law : CycleLaw.
Proof.
  intros w a b c p. split;intros [m [h g]];exists m;split;try exact h;
  apply (proj2 (seeing_law _ _ _ _ _));apply (proj1 (seeing_law _ _ _ _ _))in g;
  unfold Seen,both in *;tauto.
Qed.

Lemma in_cell (w d:nat) p : Cell w d p (Stretch (Z.of_nat d) p).
Proof.
  unfold Cell,Stretch,Within,both,leZ,mag,double,subZ,mulZ,castZ,prod,xx,yy,pt.
  cbn [fst snd]. split;nia.
Qed.

Theorem center_law : CenterLaw.
Proof.
  intros w a b c p h. apply (proj2 (capture_law _ _ _ _ _)).
  assert (f:forall x,Cell w 1%nat x x).
  { intro x. unfold Cell,Within,both,leZ,mag,double,subZ,mulZ,castZ,prod. split;nia. }
  exists 1%nat,a,b,c,p. split;[exact (Nat.lt_0_succ 0)|].
  split;[apply f|]. split;[apply f|]. split;[apply f|]. split;[apply f|exact h].
Qed.

Lemma center_only d a b (h:Cell 0%nat d a b) : b=Stretch (Z.of_nat d) a.
Proof.
  destruct b as [x y]. unfold Cell,Within,both,leZ,mag,double,subZ,mulZ,castZ,prod,xx,yy in h.
  cbn [fst snd] in h. unfold Stretch,pt,mulZ,xx,yy. f_equal;nia.
Qed.

Theorem zero_law : ZeroLaw.
Proof.
  intros a b c p h.
  destruct (proj1 (capture_law _ _ _ _ _) h)as [d [e [f [g [i [j [x [y [z [t m]]]]]]]]]].
  rewrite (center_only _ _ _ x),(center_only _ _ _ y),(center_only _ _ _ z),(center_only _ _ _ t) in m.
  exists d. split;assumption.
Qed.
