From Stdlib Require Import Arith Bool ZArith Lia List.
Import ListNotations.
Require Import SunflowerGaps OneBend BentTrial GentleTurn.

Definition late1 : Spot := (99%Z,426%Z).
Definition late2 : Spot := (369%Z,199%Z).
Definition late3 : Spot := (569%Z,34%Z).
Definition zeroZ : Zed := 0%Z.
Definition minQ : Zed := 899%Z.
Definition normQ : Zed := 1396%Z.
Definition minB : Zed := 425%Z.
Definition normB : Zed := 431%Z.
Definition gain : Zed := 497%Z.
Definition base : Zed := 2792%Z.
Definition oldGain : Zed := 3%Z.
Definition oldBase : Zed := 431%Z.
Definition strictN (a b:nat) := a<b.
Definition qX : Zed := 263%Z.
Definition qY : Zed := 1133%Z.
Definition truncA : nat := 178.
Definition truncB : nat := 179.
Definition truncD : nat := 1000.

Definition Margin : nat -> nat -> nat -> nat -> Prop :=
fun n k d e => below (plus (prod (prod two n) d) (prod k e)) (prod k d)
.

Definition Beyond : nat -> nat -> nat -> nat -> Prop :=
fun n k d e => strictN (plus (prod (prod two n) d) (prod k e)) (prod k d)
.

Definition InCell : nat -> nat -> Spot -> Spot -> Prop :=
fun d e p z => both
  (leZ (mag (double (subZ (mulZ (castZ d) (xx p)) (xx z)))) (castZ e))
  (leZ (mag (double (subZ (mulZ (castZ d) (yy p)) (yy z)))) (castZ e))
.

Definition Track : nat -> nat -> Spot -> Spot -> Spot -> Mask -> Prop :=
fun d e c a b m => both (positive d) (both (below e d)
  (both (Arm c a) (both (Arm c b) (allP (fun p => imp (yes (m p))
    (someP (fun z => both (InCell d e p z)
      (either (Segment c a z) (Segment c b z)))))))))
.

Definition BendAt : nat -> nat -> Mask -> Prop :=
fun d e m => someP (fun c => someP (fun a => someP (fun b => Track d e c a b m)))
.

Definition Enough : nat -> nat -> Prop :=
fun d e => someM (fun m => both (BendAt d e m) (below sevenN (hits report m)))
.

Definition Affordable : nat -> nat -> Prop :=
fun n k => someN (fun d => someN (fun e => both (Enough d e) (Margin n k d e)))
.

Definition Spare : nat -> nat -> Prop :=
fun n k => someN (fun d => someN (fun e => both (Enough d e) (Beyond n k d e)))
.

Definition ForGroup : Mask -> nat -> nat -> Prop :=
fun m n k => someN (fun d => someN (fun e => both (BendAt d e m) (Margin n k d e)))
.

Definition LineMask : Zed -> Zed -> Zed -> Zed -> Mask :=
fun u v h t p => smaller (mag (subZ (double (Dot u v p)) h)) t
.

Definition Narrow : nat -> nat -> Mask -> Prop :=
fun d e s => someZ (fun u => someZ (fun v => someZ (fun h => someZ (fun t =>
  both (Proper u v) (both (eqZ (mulZ (castZ d) t) (mulZ (castZ e) (Norm u v)))
  (Nested s (LineMask u v h t)))))))
.

Definition TwoNarrow : nat -> nat -> Mask -> Prop :=
fun d e m => someM (fun s => someM (fun t =>
  both (Narrow d e s) (both (Narrow d e t) (Nested m (Joint s t)))))
.

Definition Forced : Mask -> Mask -> Mask -> Prop :=
fun m s t => both (Nested (inMask quartet) s)
   (allP (fun p => imp (member report p) (imp (yes (m p))
      (imp (deny (member quartet p)) (yes (t p))))))
.

Definition AtWidth : nat -> nat -> Zed -> Zed -> Prop :=
fun d e a b => leZ (mulZ a (castZ d)) (mulZ b (castZ e))
.

Definition AtPrice : nat -> nat -> Zed -> Zed -> Prop :=
fun n k a b => leZ (mulZ b (castZ n)) (mulZ a (castZ k))
.

Definition UnderPrice : nat -> nat -> Zed -> Zed -> Prop :=
fun n k a b => ltZ (mulZ b (castZ n)) (mulZ a (castZ k))
.

Definition Binds : Zed -> Zed -> Zed -> Zed -> Field -> Prop :=
fun u v h t l => allP (fun p => imp (member l p) (yes (LineMask u v h t p)))
.

Definition ProjectionLaw : Prop :=
allN (fun d => allN (fun e => allP (fun c => allP (fun p => allP (fun z => allZ (fun u => allZ (fun v => 
  imp (InCell d e p z) (imp (OnLine u v c z)
   (yes (LineMask (mulZ (castZ d) u) (mulZ (castZ d) v)
     (double (Dot u v c)) (mulZ (castZ e) (Norm u v)) p))))))))))
.

Definition ExtensionLaw : Prop :=
allN (fun d => allN (fun e => allM (fun m => 
  imp (BendAt d e m) (TwoNarrow d e m))))
.

Definition ForcingLaw : Prop :=
allN (fun d => allN (fun e => allM (fun m => 
  imp (positive d) (imp (below e d) (imp (TwoNarrow d e m)
    (imp (below sevenN (hits report m)) (someM (fun s => someM (fun t =>
      both (Narrow d e s) (both (Narrow d e t) (Forced m s t)))))))))))
.

Definition SpanLaw : Prop :=
allZ (fun u => allZ (fun v => allZ (fun h => allZ (fun r => 
  imp (Binds u v h r quartet) (leZ (mulZ minQ (Norm u v)) (mulZ normQ r))))))
.

Definition DirectionLaw : Prop :=
allZ (fun u => allZ (fun v => allZ (fun h => allZ (fun r => 
  imp (Binds u v h r quartet) (imp (eqZ (mulZ minQ (Norm u v)) (mulZ normQ r))
  (eqZ (mulZ qY u) (mulZ qX v)))))))
.

Definition WidthLaw : Prop :=
allN (fun d => allN (fun e => 
  imp (Enough d e) (AtWidth d e minQ normQ)))
.

Definition EarlierWidthLaw : Prop :=
allN (fun d => allN (fun e => 
  imp (BendAt d e (inMask seven)) (AtWidth d e minB normB)))
.

Definition MaximumLaw : Prop :=
allN (fun n => allN (fun k => 
  imp (positive k) (iffP (Affordable n k) (AtPrice n k gain base))))
.

Definition StrictLaw : Prop :=
allN (fun n => allN (fun k => 
  imp (positive k) (iffP (Spare n k) (UnderPrice n k gain base))))
.

Definition SameSevenLaw : Prop :=
allN (fun n => allN (fun k => 
  imp (positive k) (iffP (ForGroup (inMask chosen) n k) (AtPrice n k gain base))))
.

Definition FirstSevenLaw : Prop :=
allN (fun n => allN (fun k => 
  imp (positive k) (iffP (ForGroup (inMask seven) n k) (AtPrice n k oldGain oldBase))))
.

Definition ThousandthsLaw : Prop :=
both (Affordable truncA truncD) (deny (Affordable truncB truncD))
.

Theorem projection_law : ProjectionLaw.
Proof.
  intros d e c p z u v [hx hy] line.
  unfold yes,LineMask,smaller. apply Z.leb_le.
  pose (X:=double (Z.of_nat d*xx p-xx z)%Z).
  pose (Y:=double (Z.of_nat d*yy p-yy z)%Z).
  change (Z.abs X <= Z.of_nat e)%Z in hx.
  change (Z.abs Y <= Z.of_nat e)%Z in hy.
  assert (he : subZ (double (Dot (mulZ (castZ d) u) (mulZ (castZ d) v) p))
     (double (Dot u v c)) = (u*X+v*Y)%Z).
  { unfold OnLine,eqZ in line. rewrite <-line.
    unfold X,Y,double,subZ,Dot,mulZ,addZ,castZ. ring. }
  rewrite he. unfold Norm,mag,addZ,mulZ,castZ.
  eapply Z.le_trans. apply Z.abs_triangle. rewrite !Z.abs_mul.
  replace (Z.of_nat e * (Z.abs u + Z.abs v))%Z with
    (Z.abs u * Z.of_nat e + Z.abs v * Z.of_nat e)%Z by ring.
  apply Z.add_le_mono; apply Z.mul_le_mono_nonneg_l; try apply Z.abs_nonneg; assumption.
Qed.

Lemma norm_scale (d:nat) (u v:Zed) :
    Norm (mulZ (castZ d) u) (mulZ (castZ d) v) = (Z.of_nat d*Norm u v)%Z.
Proof.
  unfold Norm,addZ,mag,mulZ,castZ. rewrite !Z.abs_mul, (Z.abs_eq (Z.of_nat d)) by lia. nia.
Qed.

Lemma ribbon (d:nat) (pos:positive d) (e:nat) (u v h:Zed) (g:Proper u v) :
    Narrow d e (LineMask (mulZ (castZ d) u) (mulZ (castZ d) v) h
      (mulZ (castZ e) (Norm u v))).
Proof.
  exists (mulZ (castZ d) u),(mulZ (castZ d) v),h,(mulZ (castZ e) (Norm u v)).
  split. exact (scale_law _ _ _ pos g). split.
  - unfold eqZ. rewrite norm_scale. unfold mulZ,castZ. nia.
  - intros p hp. exact hp.
Qed.

Theorem extension_law : ExtensionLaw.
Proof.
  intros d e m [c [a [b [pos [_ [ha [hb ok]]]]]]].
  pose (u:=Ydiff c a). pose (v:=negZ (Xdiff c a)).
  pose (i:=Ydiff c b). pose (j:=negZ (Xdiff c b)).
  exists (LineMask (mulZ (castZ d) u) (mulZ (castZ d) v)
     (double (Dot u v c)) (mulZ (castZ e) (Norm u v))),
     (LineMask (mulZ (castZ d) i) (mulZ (castZ d) j)
     (double (Dot i j c)) (mulZ (castZ e) (Norm i j))).
  split. exact (ribbon d pos e u v _ ha). split. exact (ribbon d pos e i j _ hb).
  intros p hp. destruct (ok p hp) as [z [cell [sa|sb]]].
  - unfold yes,Joint,orB. apply orb_true_iff. left. exact (projection_law _ _ _ _ _ _ _ cell (proj1 sa)).
  - unfold yes,Joint,orB. apply orb_true_iff. right. exact (projection_law _ _ _ _ _ _ _ cell (proj1 sb)).
Qed.

Lemma usable (d e:nat) (s:Mask) (pos:positive d) (small:below e d)
    (slim:Narrow d e s) : OneLine 1 s.
Proof.
  destruct slim as [u [v [h [t [g [scale sub]]]]]].
  assert (bound:(t <= Norm u v)%Z).
  { apply (proj2 (Z.mul_le_mono_pos_l _ _ (Z.of_nat d) ltac:(unfold positive in pos; lia))).
    unfold eqZ,mulZ,castZ in scale. rewrite scale.
    apply Z.mul_le_mono_nonneg_r. unfold Norm,addZ,mag.
    pose proof (Z.abs_nonneg u). pose proof (Z.abs_nonneg v). lia.
    unfold below in small. lia. }
  exists u,v,h. split. exact g. intros p hp.
  specialize (sub p hp). unfold yes,LineMask,smaller in sub. apply Z.leb_le in sub.
  unfold yes,Band,smaller,mulZ,castZ. apply Z.leb_le.
  change (mag (subZ (double (Dot u v p)) h) <= 1 * Norm u v)%Z. rewrite Z.mul_1_l. exact (Z.le_trans _ _ _ sub bound).
Qed.

Lemma order_masks (d e:nat) (m s t:Mask) (pos:positive d) (small:below e d)
    (a:Narrow d e s) (sub:Nested m (Joint s t)) (big:4<=hits report s) : Forced m s t.
Proof.
  assert (incl: Inside report s (inMask quartet)).
  { destruct (scarce s (usable d e s pos small a)) as [lo|inc].
    exact (False_rect _ (Nat.lt_irrefl 3 (Nat.le_trans _ _ _ big lo))). exact inc. }
  pose proof (reverse_inside _ _ _ incl ltac:(rewrite marked; exact big)) as rev.
  assert (inc: every quartet (inMask report)=true) by (vm_compute;reflexivity).
  split.
  - intros p hp. apply rev.
    + apply in_points. exact (proj1 (forallb_forall _ _) inc p (in_points _ _ hp)).
    + exact hp.
  - intros p hr hm no. specialize (sub p hm). unfold yes,Joint,orB in sub.
    apply orb_true_iff in sub as [x|x].
    + exfalso. exact (no (in_points _ _ (incl p hr x))).
    + exact x.
Qed.

Theorem forcing_law : ForcingLaw.
Proof.
  intros d e m pos small [s [t [a [b sub]]]] big.
  pose (finish:=someM (fun s=>someM (fun t=>both (Narrow d e s) (both (Narrow d e t) (Forced m s t))))).
  assert (first:4<=hits report s -> finish).
  { intro h. exists s,t. exact (conj a (conj b (order_masks _ _ _ _ _ pos small a sub h))). }
  assert (second:Inside report m (Joint t s) -> 4<=hits report t -> finish).
  { intros _ h. exists t,s. split. exact b. split. exact a.
    eapply (order_masks d e m t s pos small b); [|exact h].
    intros p hp. unfold Joint,orB. rewrite orb_comm. exact (sub p hp). }
  destruct (arrange report m s t finish finish (fun p _=>sub p) big first second);assumption.
Qed.

Lemma bound_proj (u v h r:Zed) (p:Spot) (inLine:yes (LineMask u v h r p)) :
   (-r <= 2*(u*xx p+v*yy p)-h <= r)%Z.
Proof.
  unfold yes,LineMask,smaller in inLine. apply Z.leb_le in inLine.
  unfold mag,subZ,double,Dot,addZ,mulZ in inLine. apply Z.abs_le in inLine. lia.
Qed.

Lemma q_data (u v h r:Zed) (hit:Binds u v h r quartet) :
    ((641*u-148*v <= r /\ -(641*u-148*v) <= r) /\
    (-492*u+115*v <= r /\ -(-492*u+115*v) <= r))%Z.
Proof.
  pose proof (bound_proj _ _ _ _ _ (hit west (or_introl eq_refl))) as w.
  pose proof (bound_proj _ _ _ _ _ (hit northQ (or_intror (or_intror (or_introl eq_refl))))) as c.
  pose proof (bound_proj _ _ _ _ _ (hit east (or_intror (or_intror (or_intror (or_introl eq_refl)))))) as e.
  unfold xx,yy,west,east,northQ in w,c,e. cbn [fst snd] in w,c,e. lia.
Qed.

Theorem span_law : SpanLaw.
Proof.
  intros u v h r hit. pose proof (q_data _ _ _ _ hit).
  unfold leZ,mulZ,minQ,Norm,addZ,mag,normQ. lia.
Qed.

Theorem direction_law : DirectionLaw.
Proof.
  intros u v h r hit exactWidth. pose proof (q_data _ _ _ _ hit).
  unfold eqZ,mulZ,minQ,Norm,addZ,mag,normQ,qY,qX in *. lia.
Qed.

Lemma t_data (u v h r:Zed)
    (p:yes (LineMask u v h r late1)) (q:yes (LineMask u v h r late2))
    (s:yes (LineMask u v h r late3)) :
    (425*(Z.abs u+Z.abs v)<=431*r)%Z.
Proof.
  pose proof (bound_proj _ _ _ _ _ p) as a.
  pose proof (bound_proj _ _ _ _ _ q) as b.
  pose proof (bound_proj _ _ _ _ _ s) as c.
  unfold xx,yy,late1,late2,late3 in a,b,c. cbn [fst snd] in a,b,c. lia.
Qed.

Lemma cancellation (d e:nat) (u v r a b:Zed) (g:Proper u v)
    (scale:eqZ (mulZ (castZ d) r) (mulZ (castZ e) (Norm u v)))
    (lo:leZ (mulZ a (Norm u v)) (mulZ b r)) : AtWidth d e a b.
Proof.
  assert (pos:(0<Norm u v)%Z).
  { unfold Proper,deny,eqZ,zz,Norm,addZ,mag in g. unfold Norm,addZ,mag.
    pose proof (Z.abs_nonneg u). pose proof (Z.abs_nonneg v). lia. }
  unfold eqZ,mulZ,castZ in scale. unfold leZ,mulZ in lo.
  unfold AtWidth,leZ,mulZ,castZ. apply (proj2 (Z.mul_le_mono_pos_r _ _ _ pos)).
  rewrite <- Z.mul_assoc, <- Z.mul_assoc, <- scale.
  replace (b*(Z.of_nat d*r))%Z with (Z.of_nat d*(b*r))%Z by ring.
  replace (a*(Z.of_nat d*Norm u v))%Z with (Z.of_nat d*(a*Norm u v))%Z by ring.
  apply Z.mul_le_mono_nonneg_l. lia. exact lo.
Qed.

Theorem width_law : WidthLaw.
Proof.
  intros d e [m [bend big]]. pose proof (extension_law _ _ _ bend) as pair.
  destruct bend as [c [a [b [pos [small _]]]]].
  destruct (forcing_law _ _ _ pos small pair big) as
    [s [t [[u [v [h [r [g [scale sub]]]]]] [_ [cover _]]]]].
  apply (cancellation d e u v r minQ normQ g scale). apply (span_law u v h r).
  intros p hp. apply sub. apply cover.
  unfold yes,inMask. destruct (in_dec spotEq p quartet). reflexivity. contradiction.
Qed.

Theorem earlier_width_law : EarlierWidthLaw.
Proof.
  intros d e bend. pose proof (extension_law _ _ _ bend) as pair.
  destruct bend as [c [a [b [pos [small _]]]]].
  assert (count:below sevenN (hits report (inMask seven))) by
    (unfold below,sevenN;rewrite round_count;reflexivity).
  destruct (forcing_law _ _ _ pos small pair count) as
    [s [t [_ [[u [v [h [r [g [scale sub]]]]]] [_ other]]]]].
  apply (cancellation d e u v r minB normB g scale).
  apply (t_data u v h r); apply sub; apply other;
    first [vm_compute; reflexivity | vm_compute; intuition congruence].
Qed.

Definition winnerJoint : Spot := ((2360066)%Z,(-240682)%Z).
Definition winnerTipA : Spot := ((-1423021)%Z,(637475)%Z).
Definition winnerTipB : Spot := ((667818)%Z,(-2116870)%Z).

Theorem winning_track : Track 2792 1798 winnerJoint winnerTipA winnerTipB (inMask chosen).
Proof.
  split. unfold positive. apply Nat.lt_0_succ.
  split. unfold below. lia.
  split. discriminate. split. discriminate.
  intros p hp. apply in_points in hp.
  destruct hp as [e|[e|[e|[e|[e|[e|[e|e]]]]]]]; try contradiction; subst p.
  - exists ((-1423021)%Z,(637475)%Z). split.
    + vm_compute; split; discriminate.
    + left. unfold Segment,both. split. vm_compute. reflexivity.
      unfold inRange. vm_compute. intuition discriminate.
  - exists ((-695635)%Z,(468629)%Z). split.
    + vm_compute; split; discriminate.
    + left. unfold Segment,both. split. vm_compute. reflexivity.
      unfold inRange. vm_compute. intuition discriminate.
  - exists ((364853)%Z,(222461)%Z). split.
    + vm_compute; split; discriminate.
    + left. unfold Segment,both. split. vm_compute. reflexivity.
      unfold inRange. vm_compute. intuition discriminate.
  - exists ((1740315)%Z,(-96821)%Z). split.
    + vm_compute; split; discriminate.
    + left. unfold Segment,both. split. vm_compute. reflexivity.
      unfold inRange. vm_compute. intuition discriminate.
  - exists ((667818)%Z,(-2116870)%Z). split.
    + vm_compute; split; discriminate.
    + right. unfold Segment,both. split. vm_compute. reflexivity.
      unfold inRange. vm_compute. intuition discriminate.
  - exists ((1013370)%Z,(-1733758)%Z). split.
    + vm_compute; split; discriminate.
    + right. unfold Segment,both. split. vm_compute. reflexivity.
      unfold inRange. vm_compute. intuition discriminate.
  - exists ((1772048)%Z,(-892615)%Z). split.
    + vm_compute; split; discriminate.
    + right. unfold Segment,both. split. vm_compute. reflexivity.
      unfold inRange. vm_compute. intuition discriminate.
Qed.

Theorem winning_corner : Area winnerJoint winnerTipA winnerTipB <> 0%Z. Proof. vm_compute. discriminate. Qed.

Theorem winning_fit : BendAt 2792 1798 (inMask chosen).
Proof. exists winnerJoint,winnerTipA,winnerTipB. exact winning_track. Qed.

Definition earlierJoint : Spot := ((569248)%Z,(-37169)%Z).
Definition earlierTipA : Spot := ((-439256)%Z,(196948)%Z).
Definition earlierTipB : Spot := ((84913)%Z,(366787)%Z).

Theorem original_track : Track 862 850 earlierJoint earlierTipA earlierTipB (inMask seven).
Proof.
  split. unfold positive. apply Nat.lt_0_succ.
  split. unfold below. lia.
  split. discriminate. split. discriminate.
  intros p hp. apply in_points in hp.
  destruct hp as [e|[e|[e|[e|[e|[e|[e|e]]]]]]]; try contradiction; subst p.
  - exists ((-439256)%Z,(196948)%Z). split.
    + vm_compute; split; discriminate.
    + left. unfold Segment,both. split. vm_compute. reflexivity.
      unfold inRange. vm_compute. intuition discriminate.
  - exists ((-214640)%Z,(144805)%Z). split.
    + vm_compute; split; discriminate.
    + left. unfold Segment,both. split. vm_compute. reflexivity.
      unfold inRange. vm_compute. intuition discriminate.
  - exists ((112904)%Z,(68768)%Z). split.
    + vm_compute; split; discriminate.
    + left. unfold Segment,both. split. vm_compute. reflexivity.
      unfold inRange. vm_compute. intuition discriminate.
  - exists ((537328)%Z,(-29759)%Z). split.
    + vm_compute; split; discriminate.
    + left. unfold Segment,both. split. vm_compute. reflexivity.
      unfold inRange. vm_compute. intuition discriminate.
  - exists ((490053)%Z,(28883)%Z). split.
    + vm_compute; split; discriminate.
    + right. unfold Segment,both. split. vm_compute. reflexivity.
      unfold inRange. vm_compute. intuition discriminate.
  - exists ((318503)%Z,(171963)%Z). split.
    + vm_compute; split; discriminate.
    + right. unfold Segment,both. split. vm_compute. reflexivity.
      unfold inRange. vm_compute. intuition discriminate.
  - exists ((84913)%Z,(366787)%Z). split.
    + vm_compute; split; discriminate.
    + right. unfold Segment,both. split. vm_compute. reflexivity.
      unfold inRange. vm_compute. intuition discriminate.
Qed.

Theorem original_corner : Area earlierJoint earlierTipA earlierTipB <> 0%Z. Proof. vm_compute. discriminate. Qed.

Theorem original_fit : BendAt 862 850 (inMask seven).
Proof. exists earlierJoint,earlierTipA,earlierTipB. exact original_track. Qed.

Lemma full_order : Enough 2792 1798.
Proof. exists (inMask chosen). split. exact winning_fit. unfold below,sevenN. rewrite count_seven. reflexivity. Qed.

Lemma best_width (d e:nat) (h:AtWidth d e minQ normQ) : 899*d<=1396*e.
Proof. unfold AtWidth,leZ,minQ,normQ,castZ,mulZ in h. lia. Qed.

Lemma positive_fit (d e:nat) (h:Enough d e) : 0<d.
Proof. destruct h as [m [[c [a [b [hd _]]]] _]]. exact hd. Qed.

Theorem maximum_law : MaximumLaw.
Proof.
  intros n k pos. unfold iffP,AtPrice,leZ,mulZ,castZ,gain,base.
  split.
  - intros [d [e [h p]]].
    pose proof (Nat.mul_le_mono_l _ _ k (best_width _ _ (width_law d e h))) as x.
    unfold Margin,below,plus,prod,two in p.
    pose proof (positive_fit _ _ h) as hd.
    enough (2792*n <=497*k) by lia.
    apply (proj2 (Nat.mul_le_mono_pos_l _ _ _ hd)). nia.
  - intro le. exists 2792,1798. split. exact full_order.
    unfold Margin,below,plus,prod,two. lia.
Qed.

Theorem strict_law : StrictLaw.
Proof.
  intros n k pos. unfold iffP,UnderPrice,ltZ,mulZ,castZ,gain,base.
  split.
  - intros [d [e [h p]]].
    pose proof (Nat.mul_le_mono_l _ _ k (best_width _ _ (width_law d e h))) as x.
    unfold Beyond,strictN,plus,prod,two in p.
    pose proof (positive_fit _ _ h) as hd.
    enough (2792*n < 497*k) by lia.
    apply (proj2 (Nat.mul_lt_mono_pos_l d _ _ hd)). nia.
  - intro le. exists 2792,1798. split. exact full_order.
    unfold Beyond,strictN,plus,prod,two. lia.
Qed.

Theorem same_seven_law : SameSevenLaw.
Proof.
  intros n k pos. split.
  - intros [d [e [h p]]]. apply (proj1 (maximum_law n k pos)).
    exists d,e. split. exists (inMask chosen). split. exact h.
    unfold below,sevenN. rewrite count_seven. reflexivity. exact p.
  - intro h. unfold AtPrice,leZ,mulZ,castZ,gain,base in h.
    exists 2792,1798. split. exact winning_fit. unfold Margin,below,plus,prod,two. lia.
Qed.

Theorem first_seven_law : FirstSevenLaw.
Proof.
  intros n k pos. unfold iffP,AtPrice,leZ,mulZ,castZ,oldGain,oldBase. split.
  - intros [d [e [h p]]].
    pose proof (earlier_width_law d e h) as a. unfold AtWidth,leZ,mulZ,castZ,minB,normB in a.
    assert (b:425*d<=431*e) by lia.
    pose proof (Nat.mul_le_mono_l _ _ k b) as x.
    unfold Margin,below,plus,prod,two in p.
    destruct h as [c [u [v [hd _]]]]. unfold positive in hd.
    enough (431*n<=3*k) by lia.
    apply (proj2 (Nat.mul_le_mono_pos_l _ _ _ hd)). nia.
  - intro h. exists 862,850. split. exact original_fit.
    unfold Margin,below,plus,prod,two. lia.
Qed.

Theorem thousandths_law : ThousandthsLaw.
Proof.
  assert (pos:positive truncD) by (unfold positive,truncD;lia).
  split.
  - apply (proj2 (maximum_law _ _ pos)). vm_compute. discriminate.
  - intro h. pose proof (proj1 (maximum_law _ _ pos) h) as bad. vm_compute in bad. contradiction.
Qed.
