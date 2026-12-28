From Stdlib Require Import Arith Bool ZArith Lia List.
Import ListNotations.
Require Import SunflowerGaps.

Definition orB (x y:bool) := orb x y.
Definition notB (x:bool) := negb x.
Definition prod (a b:nat) := a*b.
Definition double (u:Zed) := (u+u)%Z.
Definition negZ (z:Zed) := (-z)%Z.
Definition someN (p:nat -> Prop) := exists n,p n.
Definition someM (p:Mask -> Prop) := exists m,p m.
Fixpoint allLater (f:Spot -> Field -> bool) (l:Field) : bool :=
  match l with [] => true | p::r => f p r && allLater f r end.
Definition spotEq (a b:Spot) : {a=b}+{a<>b}.
Proof. decide equality; apply Z.eq_dec. Defined.
Definition inMask (l:Field) : Mask := fun p => if in_dec spotEq p l then true else false.
Definition inRange (x y z:Zed) := ((x<=z /\ z<=y) \/ (y<=z /\ z<=x))%Z.
Definition leZ (x y:Zed) := (x<=y)%Z.
Definition positive (d:nat) := 0 < d.
Definition triple (p q z:Spot) : Field := [p;q;z].

Definition Joint : Mask -> Mask -> Mask :=
fun m s p => orB (m p) (s p)
.

Definition Shared : Mask -> Mask -> Mask :=
fun m s p => andB (m p) (s p)
.

Definition Inside : Field -> Mask -> Mask -> Prop :=
fun l m t => allP (fun p => imp (member l p) (imp (yes (m p)) (yes (t p))))
.

Definition OneLine : nat -> Mask -> Prop :=
fun w m => someZ (fun u => someZ (fun v => someZ (fun h =>
  both (Proper u v) (Nested m (Band w u v h)))))
.

Definition TwoLines : nat -> Mask -> Prop :=
fun w m => someM (fun s => someM (fun t =>
  both (OneLine w s) (both (OneLine w t) (Nested m (Joint s t)))))
.

Definition Within : nat -> nat -> Zed -> Zed -> Prop :=
fun w d x y => leZ (mag (double (subZ (mulZ (castZ d) x) y))) (castZ (prod w d))
.

Definition Cell : nat -> nat -> Spot -> Spot -> Prop :=
fun w d p z => both (Within w d (xx p) (xx z)) (Within w d (yy p) (yy z))
.

Definition OnLine : Zed -> Zed -> Spot -> Spot -> Prop :=
fun u v c z => eqZ (Dot u v z) (Dot u v c)
.

Definition Segment : Spot -> Spot -> Spot -> Prop :=
fun c a z => both (OnLine (Ydiff c a) (negZ (Xdiff c a)) c z)
  (both (inRange (xx c) (xx a) (xx z)) (inRange (yy c) (yy a) (yy z)))
.

Definition Arm : Spot -> Spot -> Prop :=
fun c a => Proper (Ydiff c a) (negZ (Xdiff c a))
.

Definition Touch : nat -> nat -> Spot -> Spot -> Spot -> Spot -> Prop :=
fun w d c a b p => someP (fun z =>
  both (Cell w d p z) (either (Segment c a z) (Segment c b z)))
.

Definition Trace : nat -> nat -> Spot -> Spot -> Spot -> Mask -> Prop :=
fun w d c a b m => both (positive d) (both (Arm c a) (both (Arm c b)
  (allP (fun p => imp (yes (m p)) (Touch w d c a b p)))))
.

Definition Bend : nat -> Mask -> Prop :=
fun w m => someN (fun d => someP (fun c => someP (fun a => someP (fun b =>
  Trace w d c a b m))))
.

Definition Corner : nat -> Mask -> Prop :=
fun w m => someN (fun d => someP (fun c => someP (fun a => someP (fun b =>
  both (deny (eqZ (Area c a b) zz)) (Trace w d c a b m)))))
.

Definition Cap : nat -> Field -> nat -> Prop :=
fun w l n => allM (fun m => imp (TwoLines w m) (below (hits l m) n))
.

Definition Reaches : nat -> Field -> nat -> Prop :=
fun w l n => someM (fun m => both (Corner w m) (same (hits l m) n))
.

Definition Allowance : nat -> Field -> nat -> Prop :=
fun w l f => someM (fun m => both (Bend w m) (below (lengthOf l) (plus (hits l m) f)))
.

Definition PossibleSize : nat -> Field -> nat -> Prop :=
fun w l n => someM (fun m => both (Bend w m) (below n (hits l m)))
.

Definition Rare : nat -> Field -> nat -> Mask -> Prop :=
fun w l k t => allM (fun m => imp (OneLine w m)
    (either (below (hits l m) k) (Inside l m t)))
.

Definition PairTest : nat -> nat -> Mask -> Spot -> Spot -> Field -> bool :=
fun w k t a b l => orB (leb (hits l (Near w a b)) k)
    (andB (andB (t a) (t b)) (every l (fun p => orB (notB (Near w a b p)) (t p))))
.

Definition FlagTest : nat -> nat -> Mask -> Field -> bool :=
fun w k t l => allLater (fun a => allLater (PairTest w k t a)) l
.

Definition StripOf : nat -> nat -> Zed -> Zed -> Spot -> Mask :=
fun w d u v c => Band w (mulZ (castZ d) u) (mulZ (castZ d) v) (double (Dot u v c))
.

Definition LowerEdge : nat -> Zed -> Zed -> Spot -> Spot -> Prop :=
fun w u v p q => leZ (Dot u v p) (addZ (Dot u v q) (mulZ (castZ w) (Norm u v)))
.

Definition Supported : nat -> Mask -> Spot -> Prop :=
fun w m p => someZ (fun u => someZ (fun v =>
  both (Proper u v) (allP (fun q => imp (yes (m q)) (LowerEdge w u v p q)))))
.

Definition FitsAll : nat -> Field -> Prop :=
fun w l => someM (fun m => both (Bend w m) (Admits m l))
.

Definition InclusionLaw : Prop :=
allS (fun l => allM (fun m => allM (fun t => 
  imp (Inside l m t) (below (hits l m) (hits l t)))))
.

Definition AccountingLaw : Prop :=
allS (fun l => allM (fun m => allM (fun s => 
  same (plus (hits l (Joint m s)) (hits l (Shared m s))) (plus (hits l m) (hits l s)))))
.

Definition SegmentLaw : Prop :=
allP (fun c => allP (fun a => allP (fun z => 
  imp (yes (smaller (xx a) (xx c))) (imp (Segment c a z) (leZ (xx z) (xx c))))))
.

Definition ScaleLaw : Prop :=
allN (fun d => allZ (fun u => allZ (fun v => 
  imp (positive d) (imp (Proper u v) (Proper (mulZ (castZ d) u) (mulZ (castZ d) v))))))
.

Definition BoxLaw : Prop :=
allN (fun w => allN (fun d => allZ (fun u => allZ (fun v => allP (fun c => allP (fun p => allP (fun z => 
  imp (Cell w d p z) (imp (OnLine u v c z) (yes (StripOf w d u v c p))))))))))
.

Definition ArmLaw : Prop :=
allN (fun w => allN (fun d => allP (fun c => allP (fun a => 
  imp (positive d) (imp (Arm c a) (OneLine w (StripOf w d (Ydiff c a) (negZ (Xdiff c a)) c)))))))
.

Definition ExtensionLaw : Prop :=
allN (fun w => allM (fun m => 
  imp (Bend w m) (TwoLines w m)))
.

Definition CornerLaw : Prop :=
allN (fun w => allM (fun m => 
  imp (Corner w m) (Bend w m)))
.

Definition SingleLaw : Prop :=
allN (fun w => allS (fun l => allN (fun n => allM (fun m => 
  imp (Ceiling w l n) (imp (OneLine w m) (below (hits l m) n))))))
.

Definition DoubleLaw : Prop :=
allN (fun w => allS (fun l => allN (fun n => 
  imp (Ceiling w l n) (Cap w l (plus n n)))))
.

Definition FlagLaw : Prop :=
allN (fun w => allN (fun k => allM (fun t => allS (fun l => 
  imp (yes (FlagTest w k t l)) (Rare w l (plus k two) t)))))
.

Definition BottleneckLaw : Prop :=
allN (fun w => allS (fun l => allN (fun k => allN (fun n => allM (fun t => 
  imp (Rare w l k t) (imp (below (hits l t) n)
    (imp (below k n) (Cap w l (plus n k)))))))))
.

Definition GuaranteeLaw : Prop :=
allN (fun w => allS (fun l => allN (fun n => allN (fun f => 
  imp (Cap w l n) (imp (Reaches w l n)
    (iffP (PossibleSize w l f) (below f n)))))))
.

Definition LossLaw : Prop :=
allN (fun w => allS (fun l => allN (fun n => allN (fun f => 
  imp (Cap w l n) (imp (Reaches w l n)
    (iffP (Allowance w l f) (below (lengthOf l) (plus n f))))))))
.

Definition HalfPlaneLaw : Prop :=
allP (fun c => allP (fun a => allP (fun z => allZ (fun u => allZ (fun v => 
  imp (Arm c a) (imp (Segment c a z)
    (imp (leZ (Dot u v c) (Dot u v a)) (leZ (Dot u v c) (Dot u v z)))))))))
.

Definition EdgeLaw : Prop :=
allN (fun w => allM (fun m => allP (fun p => 
  imp (Bend w m) (imp (yes (m p)) (Supported w m p)))))
.

Definition TripleLaw : Prop :=
allN (fun w => allP (fun p => allP (fun q => allP (fun z => 
  FitsAll w (triple p q z)))))
.

Theorem inclusion_law : InclusionLaw.
Proof.
  intros l m t h. unfold below,hits. induction l as [|a r ih]. reflexivity.
  specialize (ih (fun p hp => h p (or_intror hp))).
  cbn [filter]. destruct (m a) eqn:e.
  - rewrite (h a (or_introl eq_refl) e). simpl. lia.
  - destruct (t a); simpl; lia.
Qed.

Theorem accounting_law : AccountingLaw.
Proof.
  intros l m s. unfold same,plus,hits,Joint,Shared,orB,andB.
  induction l as [|a r ih]. reflexivity.
  cbn [filter]. destruct (m a),(s a); simpl; lia.
Qed.

Theorem segment_law : SegmentLaw.
Proof.
  intros c a z h [_ [hz _]]. unfold yes,smaller in h. apply Z.leb_le in h.
  unfold inRange in hz. unfold leZ. lia.
Qed.

Theorem scale_law : ScaleLaw.
Proof.
  intros d u v pos good.
  unfold Proper,deny,eqZ,Norm,zz,mag,addZ,mulZ,castZ in *.
  unfold positive in pos. rewrite !Z.abs_mul, (Z.abs_eq (Z.of_nat d)) by lia. nia.
Qed.

Theorem box_law : BoxLaw.
Proof.
  intros w d u v c p z [hx hy] e.
  unfold OnLine,eqZ in e.
  pose (a:=double (Z.of_nat d * xx p - xx z)%Z).
  pose (b:=double (Z.of_nat d * yy p - yy z)%Z).
  change (Z.abs a <= Z.of_nat (w*d))%Z in hx.
  change (Z.abs b <= Z.of_nat (w*d))%Z in hy.
  assert (he : subZ (addZ (Dot (mulZ (castZ d) u) (mulZ (castZ d) v) p)
    (Dot (mulZ (castZ d) u) (mulZ (castZ d) v) p)) (double (Dot u v c)) = (u*a+v*b)%Z).
  { rewrite <-e. unfold a,b,double,subZ,Dot,addZ,mulZ,castZ. ring. }
  unfold yes,StripOf,Band,smaller. rewrite Z.leb_le,he.
  unfold Norm,mag,addZ,mulZ,castZ.
  pose proof (Z.abs_triangle (u*a) (v*b)) as t. rewrite !Z.abs_mul in t.
  rewrite !Z.abs_mul, (Z.abs_eq (Z.of_nat d)) by lia. rewrite Nat2Z.inj_mul in hx,hy.
  pose proof (Z.mul_le_mono_nonneg_l _ _ _ (Z.abs_nonneg u) hx).
  pose proof (Z.mul_le_mono_nonneg_l _ _ _ (Z.abs_nonneg v) hy).
  nia.
Qed.

Theorem arm_law : ArmLaw.
Proof.
  intros w d c a pos arm.
  exists (mulZ (castZ d) (Ydiff c a)),(mulZ (castZ d) (negZ (Xdiff c a))),
    (double (Dot (Ydiff c a) (negZ (Xdiff c a)) c)).
  split. exact (scale_law _ _ _ pos arm). intros p h. exact h.
Qed.

Theorem extension_law : ExtensionLaw.
Proof.
  intros w m [d [c [a [b [pos [ha [hb ok]]]]]]].
  exists (StripOf w d (Ydiff c a) (negZ (Xdiff c a)) c),
         (StripOf w d (Ydiff c b) (negZ (Xdiff c b)) c).
  split. exact (arm_law w d c a pos ha).
  split. exact (arm_law w d c b pos hb).
  intros p hp. destruct (ok p hp) as [z [cell which]].
  unfold yes,Joint,orB. apply orb_true_iff.
  destruct which as [[h _]|[h _]].
  - left. exact (box_law _ _ _ _ _ _ _ cell h).
  - right. exact (box_law _ _ _ _ _ _ _ cell h).
Qed.

Theorem corner_law : CornerLaw.
Proof. intros w m [d [c [a [b [_ h]]]]]. exists d,c,a,b. exact h. Qed.

Theorem single_law : SingleLaw.
Proof.
  intros w l n m cap [u [v [h [ok sub]]]].
  exact (Nat.le_trans _ _ _
    (inclusion_law l m (Band w u v h) (fun p _ => sub p)) (cap u v h ok)).
Qed.

Lemma combined (l:Field) (m s t:Mask) (sub:Nested m (Joint s t)) :
    hits l m <= hits l s + hits l t.
Proof.
  pose proof (inclusion_law l m (Joint s t) (fun p _ => sub p)) as h.
  pose proof (accounting_law l s t) as eq.
  unfold same,plus in eq. unfold below in h. lia.
Qed.

Theorem double_law : DoubleLaw.
Proof.
  intros w l n cap m [s [t [hs [ht sub]]]].
  exact (Nat.le_trans _ _ _ (combined l m s t sub)
    (Nat.add_le_mono _ _ _ _ (single_law w l n s cap hs) (single_law w l n t cap ht))).
Qed.

Lemma grow (l:Field) (m t:Mask) (a:Spot)
  (here:yes (m a) -> yes (t a)) (later:Inside l m t) : Inside (a::l) m t.
Proof. intros p [e|e] hp. now subst; apply here. exact (later p e hp). Qed.

Lemma first_hit (w k:nat) (a:Spot) (l:Field) (m t:Mask)
  (triangle:forall b p,yes (m b) -> yes (m p) -> yes (Near w a b p))
  (test:allLater (PairTest w k t a) l = true) :
  hits l m <= k+1 \/ (yes (t a) /\ Inside l m t).
Proof.
  induction l as [|b r ih]. left. exact (Nat.le_0_l _).
  cbn [allLater] in test. apply andb_true_iff in test as [ok ht].
  destruct (m b) eqn:e.
  - unfold PairTest,orB in ok. apply orb_true_iff in ok as [lo|flag].
    + apply Nat.leb_le in lo.
      pose proof (inclusion_law r m (Near w a b) (fun p _ => triangle b p e)) as sub.
      left. unfold below,hits in lo,sub. unfold hits. cbn [filter]. rewrite e. simpl. lia.
    + apply andb_true_iff in flag as [fab fr]. apply andb_true_iff in fab as [fa fb].
      right. split. exact fa. apply grow. exact (fun _ => fb).
      intros p hp ep. pose proof (proj1 (forallb_forall _ _) fr p hp) as f.
      unfold orB,notB in f. rewrite (triangle b p e ep) in f. exact f.
  - destruct (ih ht) as [lo|[ta tr]].
    + left. unfold hits. cbn [filter]. rewrite e. exact lo.
    + right. split. exact ta. apply grow. unfold yes. congruence. exact tr.
Qed.

Theorem flag_law : FlagLaw.
Proof.
  intros w k t l test m [u [v [h [good sub]]]].
  unfold yes,FlagTest in test. induction l as [|a r ih]. left. exact (Nat.le_0_l _).
  cbn [allLater] in test. apply andb_true_iff in test as [ta tr].
  destruct (m a) eqn:e.
  - assert (triangle:forall b p,yes (m b) -> yes (m p) -> yes (Near w a b p)).
    { intros b p hb hp. exact (strip_law _ _ _ _ _ _ _ good (sub _ e) (sub _ hb) (sub _ hp)). }
    destruct (first_hit w k a r m t triangle ta) as [low|[keep tail]].
    + left. unfold below,hits,plus,two. cbn [filter]. rewrite e. unfold hits in low. simpl. lia.
    + right. apply grow. exact (fun _ => keep). exact tail.
  - destruct (ih tr) as [low|tail].
    + left. unfold hits. cbn [filter]. rewrite e. exact low.
    + right. apply grow. unfold yes. congruence. exact tail.
Qed.

Theorem bottleneck_law : BottleneckLaw.
Proof.
  intros w l k n t small bound order m [a [b [ha [hb sub]]]].
  pose proof (combined l m a b sub) as sum.
  assert (count:forall s, Inside l s t -> hits l s <= n).
  { intros s h. exact (Nat.le_trans _ _ _ (inclusion_law _ _ _ h) bound). }
  unfold below,plus. unfold below in order.
  destruct (small a ha) as [al|ai]; destruct (small b hb) as [bl|bi].
  - unfold below in *. lia.
  - specialize (count b bi). unfold below in *. lia.
  - specialize (count a ai). unfold below in *. lia.
  - assert (subt : Inside l m t).
    { intros p hp e. specialize (sub p e). unfold yes,Joint,orB in sub.
      apply orb_true_iff in sub as [sa|sb]. exact (ai p hp sa). exact (bi p hp sb). }
    specialize (count m subt). lia.
Qed.

Theorem guarantee_law : GuaranteeLaw.
Proof.
  intros w l n f cap tight. split.
  - intros [m [bend lower]]. exact (Nat.le_trans _ _ _ lower (cap m (extension_law _ _ bend))).
  - intro le. destruct tight as [m [strict e]]. exists m. split.
    + exact (corner_law _ _ strict).
    + unfold same in e. now rewrite e.
Qed.

Theorem loss_law : LossLaw.
Proof.
  intros w l n f cap tight. split.
  - intros [m [bend lower]]. pose proof (cap m (extension_law _ _ bend)).
    unfold below,plus in *. lia.
  - intro le. destruct tight as [m [strict e]]. exists m. split.
    + exact (corner_law _ _ strict).
    + unfold same in e. now rewrite e.
Qed.
Lemma sign_step (c a z f g:Z) (hne:a<>c) (between:inRange c a z)
  (ord:(0<=g)%Z) (eq:((a-c)*f=(z-c)*g)%Z) : (0<=f)%Z.
Proof. unfold inRange in between. destruct between as [[h1 h2]|[h1 h2]]; nia. Qed.

Theorem half_plane_law : HalfPlaneLaw.
Proof.
  intros c a z u v g [onL [x y]] h. unfold leZ in h |- *.
  assert (aligned: ((yy a-yy c)*(xx z-xx c) = (xx a-xx c)*(yy z-yy c))%Z).
  { unfold OnLine,eqZ,Dot,Xdiff,Ydiff,negZ,subZ,addZ,mulZ in onL. nia. }
  assert (nn:(0<=Dot u v a-Dot u v c)%Z) by lia.
  apply Z.le_0_sub.
  destruct (Z.eq_dec (xx a) (xx c)) as [ex|ne].
  - assert (ny:yy a<>yy c).
    { intro ey. apply g. unfold Norm,eqZ,zz,mag,Ydiff,Xdiff,subZ,addZ,negZ.
      rewrite ex,ey. lia. }
    eapply sign_step. exact ny. exact y. exact nn.
    unfold Dot,addZ,mulZ.
    apply (f_equal (fun t => (u*t + v*(yy a-yy c)*(yy z-yy c))%Z)) in aligned.
    cbn beta in aligned. nia.
  - eapply sign_step. exact ne. exact x. exact nn.
    unfold Dot,addZ,mulZ.
    apply (f_equal (fun t => (v*t + u*(xx a-xx c)*(xx z-xx c))%Z)) in aligned.
    cbn beta in aligned. nia.
Qed.

Lemma deviation (w d:nat) (u v:Zed) (p r:Spot) (cell:Cell w d p r) :
  (Z.abs (2*(Z.of_nat d*Dot u v p - Dot u v r)) <= Z.of_nat d * Z.of_nat w * Norm u v)%Z.
Proof.
  destruct cell as [hx hy]. unfold Within,leZ,mag,prod,castZ,mulZ,subZ,double in hx,hy.
  rewrite Nat2Z.inj_mul in hx,hy.
  pose (a:= ((Z.of_nat d*xx p-xx r)+(Z.of_nat d*xx p-xx r))%Z).
  pose (b:= ((Z.of_nat d*yy p-yy r)+(Z.of_nat d*yy p-yy r))%Z).
  assert (he:(2*(Z.of_nat d*Dot u v p - Dot u v r)=u*a+v*b)%Z).
  { unfold Dot,addZ,mulZ,a,b. ring. }
  rewrite he. pose proof (Z.abs_triangle (u*a) (v*b)) as t. rewrite !Z.abs_mul in t.
  fold a in hx. fold b in hy.
  eapply Z.le_trans. exact t.
  unfold Norm,addZ,mag.
  replace (Z.of_nat d * Z.of_nat w * (Z.abs u + Z.abs v))%Z with
    (Z.abs u * (Z.of_nat w * Z.of_nat d) + Z.abs v * (Z.of_nat w * Z.of_nat d))%Z by ring.
  apply Z.add_le_mono; apply Z.mul_le_mono_nonneg_l; try apply Z.abs_nonneg; assumption.
Qed.

Lemma projected (w d:nat) (p r q s:Spot) (u v:Zed)
  (pos:positive d) (pr:Cell w d p r) (qs:Cell w d q s) (e:(Dot u v r<=Dot u v s)%Z) :
  LowerEdge w u v p q.
Proof.
  pose proof (deviation _ _ u v _ _ pr) as lp.
  pose proof (deviation _ _ u v _ _ qs) as lq.
  apply Z.abs_le in lp,lq. unfold LowerEdge,leZ,addZ,mulZ,castZ.
  apply (proj2 (Z.mul_le_mono_pos_l _ _ (Z.of_nat d) ltac:(unfold positive in pos; lia))).
  rewrite Z.mul_add_distr_l, (Z.mul_assoc (Z.of_nat d) (Z.of_nat w)).
  lia.
Qed.

Lemma direction (c a b:Spot) (ha:Arm c a) :
  exists u v, Proper u v /\ (Dot u v c<=Dot u v b)%Z /\
    forall z, Segment c a z -> Dot u v z = Dot u v c.
Proof.
  pose (u:=Ydiff c a). pose (v:=negZ (Xdiff c a)).
  destruct (Z_le_gt_dec (Dot u v c) (Dot u v b)) as [ok|other].
  - exists u,v. split. exact ha. split. exact ok. intros z [h _]. exact h.
  - assert (flip:forall z,Dot (-u)%Z (-v)%Z z=(- Dot u v z)%Z) by
      (intro z; unfold Dot,addZ,mulZ; nia).
    exists (-u)%Z,(-v)%Z. split.
    + unfold Proper,deny,eqZ,Norm,mag,addZ. rewrite !Z.abs_opp. exact ha.
    + split. rewrite !flip. lia.
      intros z [hz _]. change (Dot u v z=Dot u v c) in hz. rewrite !flip,hz. reflexivity.
Qed.

Lemma edge_of_arm (w d:nat) (m:Mask) (p r c a b:Spot)
  (pos:positive d) (ha:Arm c a) (hb:Arm c b)
  (ok:forall q, yes (m q) -> Touch w d c a b q) (pr:Cell w d p r) (edge:Segment c a r) :
  Supported w m p.
Proof.
  destruct (direction c a b ha) as [u [v [g [side onA]]]].
  exists u,v. split. exact g. intros q hq.
  destruct (ok q hq) as [s [cell hit]].
  apply (projected w d p r q s u v pos pr cell). rewrite (onA r edge).
  destruct hit as [sa|sb].
  - rewrite (onA s sa). lia.
  - exact (half_plane_law c b s u v hb sb side).
Qed.

Theorem edge_law : EdgeLaw.
Proof.
  intros w m p [d [c [a [b [pos [ha [hb ok]]]]]]] hp.
  destruct (ok p hp) as [r [cell [edge|edge]]].
  - exact (edge_of_arm w d m p r c a b pos ha hb ok cell edge).
  - assert (sw:forall q, yes (m q) -> Touch w d c b a q).
    { intros q hq. destruct (ok q hq) as [s [hs [h|h]]]; exists s; split; try exact hs.
      now right. now left. }
    exact (edge_of_arm w d m p r c b a pos hb ha sw cell edge).
Qed.

Lemma endpoints (p q:Spot) : exists a, Arm p a /\ Segment p a p /\ Segment p a q.
Proof.
  assert (start:forall a, Segment p a p).
  { intro a. unfold Segment,OnLine,eqZ,both,inRange. repeat split; try reflexivity; lia. }
  destruct (spotEq p q) as [h|h].
  - subst q. exists ((xx p+1)%Z,yy p). split.
    + unfold Arm,Proper,deny,eqZ,Norm,zz,addZ,mag,Ydiff,Xdiff,subZ,negZ.
      unfold xx,yy. cbn [fst snd]. lia.
    + split; apply start.
  - exists q. split.
    + destruct p as [x y], q as [z t].
      unfold Arm,Proper,deny,eqZ,Norm,zz,addZ,mag,Ydiff,Xdiff,subZ,negZ,xx,yy.
      cbn [fst snd]. intro e. apply h. f_equal; lia.
    + split. apply start. unfold Segment,OnLine,eqZ,both,inRange,Dot,Ydiff,Xdiff,negZ,subZ,addZ,mulZ.
      split. nia. split; lia.
Qed.

Theorem triple_law : TripleLaw.
Proof.
  intros w p q z. destruct (endpoints p q) as [a [ha [pa qa]]].
  destruct (endpoints p z) as [b [hb [_ zb]]].
  exists (inMask (triple p q z)). split.
  - exists 1,p,a,b. split. unfold positive. lia.
    split. exact ha. split. exact hb.
    intros r h. unfold yes,inMask in h. destruct (in_dec spotEq r (triple p q z)) as [hr|hr].
    + exists r. split.
      * unfold Cell,Within,both,leZ,mag,double,subZ,mulZ,castZ,prod. split; nia.
      * destruct hr as [e|[e|[e|e]]]; try contradiction; subst r.
        now left. now left. now right.
    + discriminate.
  - apply (proj2 (support_law _ _)). intros r hr. unfold yes,inMask.
    destruct (in_dec spotEq r (triple p q z)). reflexivity. contradiction.
Qed.
