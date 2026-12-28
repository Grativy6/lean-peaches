From Stdlib Require Import Arith Bool List ZArith Lia.
Import ListNotations.
Require Import SunflowerGaps OneBend Frames Shelter ThreeOnOne Threshold TwoEdges.
Local Open Scope Z_scope.

Definition FlexLaw : Prop :=
allN (fun w => allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (positive w) (imp (Diamond a b c p) (Quad w a b c p)))))))
.

Definition CloseLaw : Prop :=
allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (Pos a b c) (imp (eqZ (Area a b c) (Area a b p))
  (imp (eqZ (Area b c p) (Area b c a)) (Diamond a b c p)))))))
.

Definition RoundLaw : Prop :=
allN (fun w => allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (Around a b c p) (either (Quad w a b c p)
  (both (same w noneN) (Diamond a b c p))))))))
.

Lemma safe_scale (p:Z) (w:nat) n (k:(0<w)%nat) (h:2*mag p<=n)
    (hn:n=Z.of_nat (Z.to_nat n)) : mag (double p)<=castZ (prod w (Z.to_nat n)).
Proof.
  unfold mag,double,castZ,prod in *. rewrite Nat2Z.inj_mul,<-hn.
  assert (1<=Z.of_nat w)by lia. nia.
Qed.

Theorem flex_law : FlexLaw.
Proof.
  intros w a b c p pos [x y].
  set (n:=2*Length1 a p+1).
  assert (hn:0<n)by (unfold n,Length1,Norm,addZ,mag;lia).
  assert (e:n=Z.of_nat (Z.to_nat n))by (symmetry;apply Z2Nat.id;lia).
  assert (g:positive (Z.to_nat n))by (unfold positive;lia).
  set (r:=Slide n (Xdiff a p) (Ydiff a p) a).
  assert (ha:Cell w (Z.to_nat n) a r).
  { unfold r. rewrite e at 2. apply offset_law;apply safe_scale;try assumption;
      unfold n,Length1,Norm,addZ,mag;lia. }
  assert (hh:forall t,Cell w (Z.to_nat n) t (Stretch n t))
    by(intro t;pose proof (in_cell w (Z.to_nat n) t)as f;now rewrite <-e in f).
  set (o:=FarPoint 1 (n-1) (Stretch n p) (Stretch n c)).
  assert (l:0<=n-1)by lia.
  assert (s:Ray 1 (n-1) o r (Stretch n b)).
  { unfold eqZ,addZ,xx,yy in x,y. split;[change (0<1);lia|]. split;[exact l|].
    unfold both,eqZ,Xdiff,Ydiff,o,r,FarPoint,Slide,Stretch,Nudge,pt,Xdiff,Ydiff,xx,yy,subZ,addZ,mulZ,Zed.
    cbn [fst snd]. split.
    - assert (u:fst p=fst a+fst c-fst b)by lia. rewrite u. ring.
    - assert (u:snd p=snd a+snd c-snd b)by lia. rewrite u. ring. }
  assert (t:Ray 1 (n-1) o (Stretch n p) (Stretch n c)).
  { pose proof (pivot_law 1 (n-1) (Stretch n p) (Stretch n c) ltac:(change (0<1);lia) l)as f.
    assert (unit:forall q,Stretch 1 q=q)by (intros [u v];unfold Stretch,pt,xx,yy,mulZ;cbn [fst snd];now rewrite !Z.mul_1_l).
    rewrite unit,unit in f. exact f. }
  apply repeat_law. apply (proj2 (capture_law _ _ _ _ _)).
  exists (Z.to_nat n),r,(Stretch n b),(Stretch n p),(Stretch n c).
  split;[exact g|]. split;[exact ha|]. split;[apply hh|]. split;[apply hh|].
  split;[apply hh|]. exact (pair_law _ _ _ _ _ _ _ _ _ s t).
Qed.

Theorem close_law : CloseLaw.
Proof.
  intros a b c p pos e f.
  set (u:=yy a+yy c-yy b-yy p).
  set (v:=xx b+xx p-xx a-xx c).
  assert (h:Dot u v a=Dot u v b).
  { unfold u,v,Dot,addZ,mulZ. unfold eqZ,Area,Xdiff,Ydiff,subZ,mulZ in e. nia. }
  assert (g:Dot u v b=Dot u v c).
  { unfold u,v,Dot,addZ,mulZ. unfold eqZ,Area,Xdiff,Ydiff,subZ,mulZ in f. nia. }
  destruct (regular u v a b c h (eq_trans h g) ltac:(change (0<Area a b c)in pos;lia))as [x y].
  unfold u in x. unfold v in y. unfold Diamond,both,eqZ,addZ. lia.
Qed.

Theorem round_law : RoundLaw.
Proof.
 intros w a b c p h.
 destruct (Z.eq_dec (Area a b c) (Area a b p))as [e|e].
 - assert (u:Around b c p a).
   { destruct h as [k [l [m n]]]. unfold Around,both,Pos.
     rewrite (rotate_area b c p),<-(rotate_area a b c),(rotate_area p a b),<-(rotate_area c p a).
     unfold Pos in *. tauto. }
   destruct (Z.eq_dec (Area b c p) (Area b c a))as [f|f].
   + pose proof (close_law _ _ _ _ (proj1 h) e f)as l.
     destruct w as [|w];[right;split;[reflexivity|exact l]|left;exact (flex_law _ _ _ _ _ (Nat.lt_0_succ w) l)].
   + left. apply (proj2 (cycle_law _ _ _ _ _)). exact (TwoEdges.support_law _ _ _ _ _ u f).
 - left. exact (TwoEdges.support_law _ _ _ _ _ h e).
Qed.
