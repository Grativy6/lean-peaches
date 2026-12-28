From Stdlib Require Import Arith Bool ZArith Lia List.
Import ListNotations.
Require Import SunflowerGaps OneBend BentTrial GentleTurn Clearance ThreeCorners.

Definition startB : Spot := (239%Z,(-758)%Z).
Definition middleB : Spot := (363%Z,(-621)%Z).
Definition finishB : Spot := (635%Z,(-320)%Z).
Definition bRun : Zed := 551917%Z.
Definition bRise : Zed := 612347%Z.
Definition top : Zed := 419471661%Z.
Definition bottom : Zed := 232137350%Z.
Definition tenK : Zed := 10000%Z.
Definition slotL : Zed := 8997%Z.
Definition slotR : Zed := 9014%Z.
Definition hingeD : Zed := 239698092%Z.
Definition hingeX : Zed := 202579217873%Z.
Definition hingeY : Zed := (-20654479409)%Z.
Definition contactD : Zed := 23255988282024%Z.
Definition contactE : Zed := 14976456637206%Z.
Definition pivot5 : Spot := (19654640876474206%Z,(-2003938901219998)%Z).
Definition endQ : Spot := ((-11853065795513637)%Z,5309853556620075%Z).
Definition endB : Spot := (5565669427722339%Z,(-17635527346092795)%Z).
Definition up : bool := true.
Definition down : bool := false.

Definition CoreHit : nat -> nat -> Spot -> Spot -> Spot -> Prop :=
fun d e c a p => someP (fun z => both (InCell d e p z) (Segment c a z))
.

Definition CoreSet : nat -> nat -> Spot -> Spot -> Mask -> Prop :=
fun d e c a t => allP (fun p => imp (yes (t p)) (CoreHit d e c a p))
.

Definition Ordered : nat -> nat -> Spot -> Spot -> Spot -> Prop :=
fun d e c a b => both (positive d) (both (below e d) (both (Arm c a) (both (Arm c b)
  (both (allP (fun p => imp (member quartet p) (CoreHit d e c a p)))
  (someM (fun t => both (CoreSet d e c b t) (below threeN (hits Away t))))))))
.

Definition FieldFit : nat -> nat -> Spot -> Spot -> Spot -> Prop :=
fun d e c a b => someM (fun m => both (Track d e c a b m) (below sevenN (hits report m)))
.

Definition Full : nat -> nat -> Spot -> Spot -> Spot -> Prop :=
fun d e c a b => both (FieldFit d e c a b)
  (leZ (mulZ normQ (castZ e)) (mulZ minQ (castZ d)))
.

Definition Tight : nat -> nat -> Prop :=
fun d e => eqZ (mulZ minQ (castZ d)) (mulZ normQ (castZ e))
.

Definition Erase : Spot -> Field :=
fun p => filterOn Away (fun z => notB (inMask (solo p) z))
.

Definition Accept : Spot -> Spot -> bool :=
fun p r => Pair up down tenK slotL slotR p r
.

Definition Trio : Mask -> Prop :=
fun t => both (yes (t startB)) (both (yes (t middleB)) (yes (t finishB)))
.

Definition CrossPair : nat -> nat -> Spot -> Spot -> Prop :=
fun d e p r => both (InCell d e startB p) (InCell d e finishB r)
.

Definition Slash : nat -> nat -> Spot -> Spot -> Prop :=
fun d e p r => both
  (both (eqZ (double (subZ (xx p) (mulZ (castZ d) (xx startB)))) (castZ e))
        (eqZ (double (subZ (yy p) (mulZ (castZ d) (yy startB)))) (negZ (castZ e))))
  (both (eqZ (double (subZ (xx r) (mulZ (castZ d) (xx finishB)))) (negZ (castZ e)))
        (eqZ (double (subZ (yy r) (mulZ (castZ d) (yy finishB)))) (castZ e)))
.

Definition Locked : nat -> Spot -> Prop :=
fun d c => both (eqZ (mulZ hingeD (xx c)) (mulZ hingeX (castZ d)))
  (eqZ (mulZ hingeD (yy c)) (mulZ hingeY (castZ d)))
.

Definition Cost : Spot -> Spot -> Spot -> Prop :=
fun c a b => both (ltZ zz (Product c a b))
  (leZ (mulZ bottom (mag (Area c a b))) (mulZ top (Product c a b)))
.

Definition Optimal : Spot -> Spot -> Spot -> Prop :=
fun c a b => both (ltZ zz (Product c a b))
  (eqZ (mulZ bottom (mag (Area c a b))) (mulZ top (Product c a b)))
.

Definition Pins : nat -> nat -> Spot -> Spot -> Spot -> Prop :=
fun d e c a b => both (Locked d c) (both
  (eqZ (mulZ qY (Ydiff c a)) (negZ (mulZ qX (Xdiff c a))))
  (both (eqZ (mulZ bRun (Ydiff c b)) (mulZ bRise (Xdiff c b)))
  (both (CoreHit d e c b middleB) (someP (fun p => someP (fun r =>
    both (Segment c b p) (both (Segment c b r) (Slash d e p r))))))))
.

Definition BinaryCell : Zed -> Zed -> Spot -> Spot -> Prop :=
fun d e p z => both
  (leZ (mag (double (subZ (mulZ d (xx p)) (xx z)))) e)
  (leZ (mag (double (subZ (mulZ d (yy p)) (yy z)))) e)
.

Definition Certificate : Zed -> Zed -> Spot -> Spot -> Spot -> Prop :=
fun d e c a b => both (ltZ zz d) (both (leZ zz e) (both (leZ e d)
  (both (eqZ (mulZ minQ d) (mulZ normQ e)) (both (Arm c a) (both (Arm c b)
  (allP (fun p => imp (member chosen p) (someP (fun z => both (BinaryCell d e p z)
    (either (Segment c a z) (Segment c b z)))))))))))
.

Definition CanOpen : Zed -> Zed -> Prop :=
fun n k => someN (fun d => someN (fun e => someP (fun c => someP (fun a => someP (fun b =>
  both (Full d e c a b) (leZ (mulZ n (Product c a b)) (mulZ k (mag (Area c a b)))))))))
.

Definition ExactWidthLaw : Prop :=
allN (fun d => allN (fun e => allP (fun c => allP (fun a => allP (fun b =>
  imp (Full d e c a b) (Tight d e))))))
.

Definition AssignmentLaw : Prop :=
allN (fun d => allN (fun e => allP (fun c => allP (fun a => allP (fun b =>
  imp (FieldFit d e c a b) (either (Ordered d e c a b) (Ordered d e c b a)))))))
.

Definition ScreenLaw : Prop :=
both (yes (NoTriple Accept (Erase startB)))
 (both (yes (NoTriple Accept (Erase middleB))) (yes (NoTriple Accept (Erase finishB))))
.

Definition NamesLaw : Prop :=
allM (fun t =>
  imp (below threeN (hits Away t)) (imp
    (allP (fun p => allP (fun r => imp (yes (t p)) (imp (yes (t r)) (yes (Accept p r))))))
    (Trio t)))
.

Definition SpanPairLaw : Prop :=
allN (fun d => allN (fun e => allP (fun p => allP (fun r =>
  imp (positive d) (imp (Tight d e) (imp (CrossPair d e p r)
    (both (ltZ zz (Xdiff p r))
      (both (leZ (mulZ bRun (Ydiff p r)) (mulZ bRise (Xdiff p r)))
        (imp (eqZ (mulZ bRun (Ydiff p r)) (mulZ bRise (Xdiff p r))) (Slash d e p r))))))))))
.

Definition AngleLaw : Prop :=
allN (fun d => allN (fun e => allP (fun c => allP (fun a => allP (fun b =>
  imp (Full d e c a b) (Cost c a b))))))
.

Definition RigidityLaw : Prop :=
allN (fun d => allN (fun e => allP (fun c => allP (fun a => allP (fun b =>
  imp (Full d e c a b) (imp (Optimal c a b)
    (either (Pins d e c a b) (Pins d e c b a))))))))
.

Definition LiftLaw : Prop :=
allZ (fun u => allZ (fun v => allP (fun c => allP (fun a => allP (fun b =>
  imp (Certificate u v c a b)
    (someN (fun d => someN (fun e => both (Full d e c a b)
      (both (eqZ (castZ d) u) (eqZ (castZ e) v))))))))))
.

Definition ContactLaw : Prop :=
Certificate contactD contactE pivot5 endQ endB
.

Definition RatioLaw : Prop :=
Optimal pivot5 endQ endB
.

Definition AttainedLaw : Prop :=
someN (fun d => someN (fun e => someP (fun c => someP (fun a => someP (fun b =>
  both (Full d e c a b) (Optimal c a b))))))
.

Definition BudgetLaw : Prop :=
allZ (fun n => allZ (fun k =>
  imp (ltZ zz k) (iffP (CanOpen n k) (leZ (mulZ bottom n) (mulZ top k)))))
.

Definition RefundLaw : Prop :=
both (ltZ (mulZ bottom (mag (Area winnerJoint winnerTipA winnerTipB)))
          (mulZ top (Product winnerJoint winnerTipA winnerTipB)))
  (ltZ (mulZ rho top) (mulZ kappa bottom))
.

Theorem exact_width_law : ExactWidthLaw.
Proof.
  intros d e c a b [[m [tr many]] hi].
  exact (Z.le_antisymm _ _ (width_law d e (ex_intro _ m
    (conj (ex_intro _ c (ex_intro _ a (ex_intro _ b tr))) many))) hi).
Qed.

Lemma outwards (d e:nat) (c a p:Spot) (small:below e d)
    (h:CoreHit d e c a p) : Reach d c a p.
Proof.
  destruct h as [z [[x y] seg]]. exists z. split. 2:exact seg.
  unfold Cell,both,Within,leZ,castZ,prod,yesN. unfold leZ,castZ in x,y. unfold below in small.
  split;lia.
Qed.

Lemma loosen (d e:nat) (c a:Spot) (s:Mask) (small:below e d)
    (sv:CoreSet d e c a s) : Serves d c a s.
Proof. intros p h. exact (outwards _ _ _ _ _ small (sv p h)). Qed.

Lemma assign_core (d w:nat) (c a b:Spot) (m:Mask) (h:Track d w c a b m) (l:Field) :
  exists s t, CoreSet d w c a s /\ CoreSet d w c b t /\ Inside l m (Joint s t).
Proof.
  induction l as [|p l ih].
  - exists (fun _=>false),(fun _=>false). split.
    + intros q e. discriminate.
    + split. intros q e. discriminate. intros q hq. contradiction.
  - destruct ih as [s [t [sa [tb sub]]]].
    destruct (m p) eqn:e.
    + destruct (proj2 (proj2 (proj2 (proj2 h))) p e) as [z [cell [leftArm|rightArm]]].
      * exists (fun x=>if spotEq x p then true else s x),t. split.
        -- intros q hq. destruct (spotEq q p) as [eq|ne].
           ++ subst q. exists z. exact (conj cell leftArm).
           ++ exact (sa q hq).
        -- split. exact tb. intros q hq f. unfold Joint,orB.
           destruct (spotEq q p) as [eq|ne]. reflexivity.
           destruct hq as [eq|hq]. congruence. exact (sub q hq f).
      * exists s,(fun x=>if spotEq x p then true else t x). split. exact sa.
        split.
        -- intros q hq. destruct (spotEq q p) as [eq|ne].
           ++ subst q. exists z. exact (conj cell rightArm).
           ++ exact (tb q hq).
        -- intros q hq f. unfold Joint,orB.
           destruct (spotEq q p) as [eq|ne]. now rewrite orb_true_r.
           destruct hq as [eq|hq]. congruence. exact (sub q hq f).
    + exists s,t. split. exact sa. split. exact tb.
      intros q [eq|hq] f. subst q. unfold yes in f. congruence. exact (sub q hq f).
Qed.

Lemma group_core (d w:nat) (c a b:Spot) (m s t:Mask)
  (pos:positive d) (small:below w d) (ha:Arm c a) (hb:Arm c b)
  (sa:CoreSet d w c a s) (tb:CoreSet d w c b t) (cov:Inside report m (Joint s t))
  (big:7<=hits report m) (hs:4<=hits report s) : Ordered d w c a b.
Proof.
  assert (sub : Inside report s (inMask quartet)).
  { destruct (scarce s (lineOf d c a s pos ha (loosen _ _ _ _ _ small sa))) as [bad|ok].
    unfold below in bad. lia. exact ok. }
  pose proof (reverse_inside _ _ _ sub ltac:(rewrite marked;exact hs)) as rev.
  assert (inc:every quartet (inMask report)=true) by (vm_compute; reflexivity).
  split. exact pos. split. exact small. split. exact ha. split. exact hb. split.
  - intros p hp. apply sa. apply rev.
    + apply in_points. exact (proj1 (forallb_forall _ _) inc p hp).
    + unfold yes,inMask. destruct (in_dec spotEq p quartet). reflexivity. contradiction.
  - exists t. split. exact tb.
    pose proof (subtract_key _ _ _ _ _ sub cov) as h.
    exact (pay _ _ _ h marked big).
Qed.

Theorem assignment_law : AssignmentLaw.
Proof.
  intros d w c a b [m [tr big]]. destruct (assign_core _ _ _ _ _ _ tr report) as [s [t [sa [tb cov]]]].
  destruct tr as [pos [small [ha [hb _]]]].
  exact (arrange report m s t _ _ cov big
    (group_core d w c a b m s t pos small ha hb sa tb cov big)
    (fun rev => group_core d w c b a m t s pos small hb ha tb sa rev big)).
Qed.


Theorem screen_law : ScreenLaw.
Proof. split. vm_compute. reflexivity. split;vm_compute;reflexivity. Qed.

Lemma indispensable (t:Mask) (p:Spot) (many:3<=hits Away t)
    (ok:forall a b,yes (t a) -> yes (t b) -> yes (Accept a b))
    (test:yes (NoTriple Accept (Erase p))) : yes (t p).
Proof.
  destruct (t p) eqn:f. reflexivity.
  assert (eq:forall x, In x Away -> yes (t x) -> yes (notB (inMask (solo p) x))).
  { intros x _ h. unfold yes,notB,inMask,solo.
    destruct (in_dec spotEq x [p]) as [[e|e]|]. subst x. unfold yes in h;congruence.
    contradiction. reflexivity. }
  assert (a:3 <= hits (Erase p) t).
  { unfold Erase. rewrite (restrict_count _ _ _ eq). exact many. }
  exact (False_rect _ (eliminate (Erase p) t Accept a ok test)).
Qed.

Theorem names_law : NamesLaw.
Proof.
  intros t c ok. destruct screen_law as [s [m f]].
  exact (conj (indispensable _ _ c ok s) (conj (indispensable _ _ c ok m)
    (indispensable _ _ c ok f))).
Qed.

Theorem span_pair_law : SpanPairLaw.
Proof.
  intros d e p r pos eq [hp hr].
  pose proof (box _ _ _ _ hp) as bp. pose proof (box _ _ _ _ hr) as br.
  unfold Tight,eqZ,mulZ,castZ,minQ,normQ in eq. unfold positive in pos.
  unfold Slash,both,ltZ,zz,leZ,imp,eqZ,bRun,bRise,negZ,mulZ,Xdiff,Ydiff,subZ,double,castZ,xx,yy,startB,finishB.
  unfold xx,yy,startB,finishB in bp,br. cbn [fst snd] in bp,br |- *. lia.
Qed.

Lemma q_line (d e:nat) (c a b:Spot) (ord:Ordered d e c a b) (tight:Tight d e) :
  (1133 * Ydiff c a = -(263 * Xdiff c a) /\
    2 * (263 * xx c + 1133 * yy c) = 249287 * Z.of_nat d)%Z.
Proof.
  destruct ord as [pos [_ [arm [_ [reach _]]]]].
  destruct (reach west (or_introl eq_refl)) as [p [ph [ps _]]].
  destruct (reach northQ (or_intror (or_intror (or_introl eq_refl)))) as [q [qh [qs _]]].
  destruct (reach east (or_intror (or_intror (or_intror (or_introl eq_refl))))) as [r [rh [rs _]]].
  unfold Tight,eqZ,mulZ,castZ,minQ,normQ in tight.
  unfold OnLine,eqZ in ps,qs,rs. unfold positive in pos.
  assert (h:Holds d e p q r (Ydiff c a) (negZ (Xdiff c a))).
  { unfold Holds. split. exact pos. split. lia. split. exact arm. split. exact ph.
    split. exact qh. split. exact rh. split;congruence. }
  pose proof (ThreeCorners.slope _ _ _ _ _ _ _ h) as dir.
  pose proof (proj1 (corners _ _ _ _ _ _ _ h)) as off.
  pose proof (equal_read _ _ _ _ arm dir ps) as eq.
  unfold negZ in dir. unfold AtOffset,xx,yy,west in off.
  cbn [fst snd] in off. unfold xx,yy in eq |- *. lia.
Qed.

Definition TwoPins (d e:nat) (c b:Spot) :=
  CoreHit d e c b middleB /\ exists p r, Segment c b p /\ Segment c b r /\ Slash d e p r.

Lemma contender (d e:nat) (c b:Spot) (z w:Z) (t:Mask)
    (pos:positive d) (eq:Tight d e) (sv:CoreSet d e c b t)
    (many:3 <= hits Away t) (hz:(0 < z)%Z) (coarse:(395*w <= 439*z)%Z)
    (pair:forall p q, yes (t p) -> yes (t q) -> LowerEdge 1 w (-z)%Z p q)
    (straight:forall p r, Segment c b p -> Segment c b r -> (w*Xdiff p r = z*Ydiff p r)%Z)
    (bid:(612347*z <= 551917*w)%Z) :
    (551917*w = 612347*z)%Z /\ TwoPins d e c b.
Proof.
  assert (arc: Arc w z tenK slotL slotR).
  { unfold Arc,both,ltZ,leZ,zz,mulZ,tenK,slotL,slotR. lia. }
  assert (all:Trio t).
  { apply names_law. exact many. intros p q hp hq.
    unfold yes,Accept,Pair,andB. apply andb_true_iff.
    split; apply (check_edge up down w z tenK slotL slotR _ _ ltac:(unfold tenK;lia) ltac:(lia) arc);
      apply pair;assumption. }
  destruct all as [lo [mid hi]].
  destruct (sv _ lo) as [p [ph ps]]. destruct (sv _ hi) as [r [rh rs]].
  destruct (span_pair_law d e p r pos eq (conj ph rh)) as [dx [dy pin]].
  unfold ltZ,zz in dx. unfold leZ,mulZ,bRun,bRise in dy.
  pose proof (Z.mul_le_mono_nonneg_r _ _ _ ltac:(exact (Z.lt_le_incl _ _ dx)) bid) as k.
  pose proof (Z.mul_le_mono_nonneg_l _ _ _ ltac:(exact (Z.lt_le_incl _ _ hz)) dy) as v.
  pose proof (straight p r ps rs) as u.
  assert (cc:(551917*w*Xdiff p r = z*(551917*Ydiff p r))%Z).
  { rewrite <-Z.mul_assoc,u. ring. }
  assert (dd:(612347*z*Xdiff p r = z*(612347*Xdiff p r))%Z) by ring.
  rewrite cc,dd in k. split.
  - apply (Z.mul_reg_r _ _ (Xdiff p r));lia.
  - split. exact (sv _ mid). exists p,r. split. exact ps. split. exact rs.
    apply pin. unfold eqZ,mulZ,bRun,bRise. apply (Z.mul_reg_l _ _ z);try lia.
Qed.

Lemma turn_algebra (x y z w:Z) (xpos:(0<x)%Z) (zpos:(0<z)%Z)
    (first:(1133*y = -(263*x))%Z) (lower:(-3*z <= w)%Z) (bound:(551917*w <= 612347*z)%Z) :
    (0 < x*z+y*w /\ 232137350*Z.abs (x*w-y*z) <= 419471661*(x*z+y*w) /\
     (232137350*Z.abs (x*w-y*z) = 419471661*(x*z+y*w) -> 551917*w = 612347*z))%Z.
Proof.
  pose proof (Z.mul_le_mono_nonneg_l _ _ _ (Z.lt_le_incl _ _ xpos) lower) as a.
  pose proof (Z.mul_le_mono_nonneg_l _ _ _ (Z.lt_le_incl _ _ xpos) bound) as b.
  pose proof (Z.mul_pos_pos _ _ xpos zpos) as h.
  assert (y1:(1133*(y*z) = -(263*(x*z)))%Z) by (rewrite Z.mul_assoc,first;ring).
  assert (y2:(1133*(y*w) = -(263*(x*w)))%Z) by (rewrite Z.mul_assoc,first;ring).
  assert (low:(-3*(x*z) <= x*w)%Z) by nia.
  assert (hi:(551917*(x*w) <= 612347*(x*z))%Z) by nia.
  assert (L:(232137350*(x*w-y*z) <= 419471661*(x*z+y*w))%Z) by lia.
  assert (R:(-419471661*(x*z+y*w) < 232137350*(x*w-y*z))%Z) by lia.
  split. lia. split.
  - destruct (Z_le_gt_dec 0 (x*w-y*z)). rewrite Z.abs_eq; lia. rewrite Z.abs_neq; lia.
  - intro eq.
    assert (u:(551917*(x*w) = 612347*(x*z))%Z).
    { destruct (Z_le_gt_dec 0 (x*w-y*z)). rewrite Z.abs_eq in eq;lia. rewrite Z.abs_neq in eq;lia. }
    apply (Z.mul_reg_l _ _ x); [lia|].
    replace (x*(551917*w))%Z with (551917*(x*w))%Z by ring.
    replace (x*(612347*z))%Z with (612347*(x*z))%Z by ring. exact u.
Qed.

Lemma meet (d e:nat) (c b:Spot) (tight:Tight d e)
    (first:(2*(263*xx c+1133*yy c)=249287*Z.of_nat d)%Z)
    (nz:Xdiff c b<>0%Z) (second:(551917*Ydiff c b=612347*Xdiff c b)%Z)
    (pins:TwoPins d e c b) : Locked d c.
Proof.
  destruct pins as [_ [p [r [[line _] [_ [hp _]]]]]].
  unfold OnLine,eqZ,Dot,addZ,mulZ,negZ in line.
  assert (level:(612347*xx p-551917*yy p=612347*xx c-551917*yy c)%Z).
  { apply (Z.mul_reg_l _ _ (Xdiff c b));try exact nz.
    pose proof (f_equal (fun k => (k*xx p)%Z) second) as ep.
    pose proof (f_equal (fun k => (k*xx c)%Z) second) as ec.
    cbn beta in ep,ec. nia. }
  unfold Tight,minQ,normQ,eqZ,mulZ,castZ in tight.
  unfold both,eqZ,double,subZ,mulZ,castZ,negZ,startB in hp.
  change ((xx p-Z.of_nat d*239+(xx p-Z.of_nat d*239)=Z.of_nat e) /\
    (yy p-Z.of_nat d*(-758)+(yy p-Z.of_nat d*(-758))= - Z.of_nat e))%Z in hp.
  assert (bLine:(612347*xx c-551917*yy c=565078902*Z.of_nat d)%Z) by lia.
  unfold Locked,both,eqZ,mulZ,castZ,hingeD,hingeX,hingeY. lia.
Qed.

Lemma forward (d e:nat) (c b:Spot) (t:Mask) (x y z w:Z)
    (pos:positive d) (eq:Tight d e) (sv:CoreSet d e c b t) (many:3<=hits Away t)
    (hx:(0<x)%Z) (hz:(0<z)%Z) (first:(1133*y= -(263*x))%Z)
    (rough:(-3*z<=w /\ 395*w<=439*z)%Z)
    (pair:forall p q, yes (t p) -> yes (t q) -> LowerEdge 1 w (-z)%Z p q)
    (straight:forall p r, Segment c b p -> Segment c b r -> (w*Xdiff p r = z*Ydiff p r)%Z) :
    (0 < x*z+y*w /\ 232137350*Z.abs (x*w-y*z) <= 419471661*(x*z+y*w) /\
    (232137350*Z.abs (x*w-y*z) = 419471661*(x*z+y*w) ->
      551917*w=612347*z /\ TwoPins d e c b))%Z.
Proof.
  pose proof (contender _ _ _ _ _ _ _ pos eq sv many hz (proj2 rough) pair straight) as go.
  assert (limit:(551917*w<=612347*z)%Z).
  { destruct (Z_le_gt_dec (612347*z) (551917*w)) as [k|k]. rewrite (proj1 (go k)). lia. lia. }
  destruct (turn_algebra _ _ _ _ hx hz first (proj1 rough) limit) as [p [a h]].
  split. exact p. split. exact a. intro opt. apply go. rewrite (h opt). lia.
Qed.

Lemma normalize (d e:nat) (c b:Spot) (t s:Mask) (x y z w:Z)
    (pos:positive d) (eq:Tight d e) (sv:CoreSet d e c b t) (many:3<=hits Away t)
    (sg:(0<x*z)%Z) (first:(1133*y= -(263*x))%Z)
    (k:3<=hits Away s) (edge:Side w (-z)%Z s \/ Side (-w)%Z z s)
    (pair:forall p q, yes (t p) -> yes (t q) -> LowerEdge 1 w (-z)%Z p q)
    (straight:forall p r, Segment c b p -> Segment c b r -> (w*Xdiff p r = z*Ydiff p r)%Z) :
    (0 < x*z+y*w /\ 232137350*Z.abs (x*w-y*z) <= 419471661*(x*z+y*w) /\
    (232137350*Z.abs (x*w-y*z) = 419471661*(x*z+y*w) ->
      551917*w=612347*z /\ TwoPins d e c b))%Z.
Proof.
  destruct (Z_lt_ge_dec 0 z) as [hz|hz].
  - assert (hx:(0<x)%Z) by nia.
    exact (forward _ _ _ _ _ _ _ _ _ pos eq sv many hx hz first (second_slope z w s hz k edge) pair straight).
  - assert (hx:(0< -x)%Z) by nia. assert (zp:(0< -z)%Z) by nia.
    assert (alt:Side (-w)%Z (-(-z))%Z s \/ Side (-(-w))%Z (-z)%Z s).
    { rewrite !Z.opp_involutive. now destruct edge;auto. }
    assert (paired:forall p q, yes (t p) -> yes (t q) -> LowerEdge 1 (-w)%Z (-(-z))%Z p q).
    { intros p q hp hq. pose proof (pair q p hq hp) as l.
      unfold LowerEdge,leZ,Dot,Norm,mag,addZ,mulZ,castZ in l |- *.
      rewrite !Z.abs_opp in l |- *. nia. }
    assert (st:forall p r, Segment c b p -> Segment c b r -> (-w*Xdiff p r = -z*Ydiff p r)%Z).
    { intros p r hp hr. rewrite !Z.mul_opp_l, (straight p r hp hr). reflexivity. }
    pose proof (forward d e c b t (-x) (-y) (-z) (-w) pos eq sv many hx zp ltac:(lia)
      (second_slope (-z)%Z (-w)%Z s zp k alt) paired st) as f.
    rewrite !Z.mul_opp_opp in f. destruct f as [u [v m]]. split. exact u. split. exact v.
    intro opt. destruct (m opt) as [pin rest]. split. lia. exact rest.
Qed.

Lemma resolve (d e:nat) (c a b:Spot) (ord:Ordered d e c a b)
    (tight:Tight d e) : Cost c a b /\ (Optimal c a b -> Pins d e c a b).
Proof.
  destruct (q_line _ _ _ _ _ ord tight) as [dir level].
  destruct ord as [pos [small [ha [hb [q [t [sv many]]]]]]].
  pose proof (loosen _ _ _ _ _ small sv) as relaxed.
  assert (role:Role d c a b).
  { split. exact pos. split. exact ha. split. exact hb. split.
    intros p h. exact (outwards _ _ _ _ _ small (q p h)). exists t. exact (conj relaxed many). }
  pose proof (common_side_law _ _ _ _ role) as sg.
  destruct (GentleTurn.edge_law _ _ _ _ role) as [s [k edge]].
  pose (x:=Xdiff c a). pose (y:=Ydiff c a).
  pose (z:=Xdiff c b). pose (w:=Ydiff c b).
  change (0<x*z)%Z in sg.
  assert (pair:forall p r, yes (t p) -> yes (t r) -> LowerEdge 1 w (-z)%Z p r).
  { intros p r hp hr. exact (along _ _ _ _ _ pos (relaxed _ hp) (relaxed _ hr)). }
  assert (st:forall p r, Segment c b p -> Segment c b r -> (w*Xdiff p r=z*Ydiff p r)%Z).
  { intros p r [hp _] [hr _]. unfold OnLine,eqZ in hp,hr.
    assert (l:Dot w (-z)%Z p=Dot w (-z)%Z r) by exact (eq_trans hp (eq_sym hr)).
    unfold Dot,addZ,mulZ in l. unfold Xdiff,Ydiff,subZ. nia. }
  destruct (normalize d e c b t s x y z w pos tight sv many sg dir k edge pair st) as [acute [bound rigid]].
  split. exact (conj acute bound).
  intros [_ opt]. destruct (rigid opt) as [pin other].
  assert (nz:z<>0%Z) by nia.
  exact (conj (meet _ _ _ _ tight level nz pin other) (conj dir (conj pin other))).
Qed.

Lemma swap (c a b:Spot) :
    Product c b a=Product c a b /\ mag (Area c b a)=mag (Area c a b).
Proof.
  split. unfold Product,addZ,mulZ. nia.
  assert (h: Area c b a=(-Area c a b)%Z) by (unfold Area,subZ,mulZ;nia).
  unfold mag. now rewrite h,Z.abs_opp.
Qed.

Theorem angle_law : AngleLaw.
Proof.
  intros d e c a b h. pose proof (exact_width_law _ _ _ _ _ h) as t.
  destruct (assignment_law _ _ _ _ _ (proj1 h)) as [q|q].
  - exact (proj1 (resolve _ _ _ _ _ q t)).
  - pose proof (proj1 (resolve _ _ _ _ _ q t)) as z.
    destruct (swap c a b) as [p u]. unfold Cost in z. now rewrite p,u in z.
Qed.

Theorem rigidity_law : RigidityLaw.
Proof.
  intros d e c a b h opt. pose proof (exact_width_law _ _ _ _ _ h) as t.
  destruct (assignment_law _ _ _ _ _ (proj1 h)) as [q|q].
  - left. exact (proj2 (resolve _ _ _ _ _ q t) opt).
  - right. apply (proj2 (resolve _ _ _ _ _ q t)).
    destruct (swap c a b) as [p u]. unfold Optimal. now rewrite p,u.
Qed.

(* The contact certificate stays in binary. Convert back to the original
   Track only in this general proof, avoiding a huge unary numeral. *)
Theorem lift_law : LiftLaw.
Proof.
  intros u v c a b [pu [pv [small [q [ha [hb ok]]]]]].
  unfold ltZ,leZ,zz in pu,pv,small.
  assert (du: Z.of_nat (Z.to_nat u)=u) by lia.
  assert (ev: Z.of_nat (Z.to_nat v)=v) by lia.
  exists (Z.to_nat u),(Z.to_nat v). split. 2:exact (conj du ev).
  split.
  - exists (inMask GentleTurn.chosen). split.
    + split. unfold positive. lia. split. unfold below. lia. split. exact ha. split. exact hb.
      intros p hp. destruct (ok p (in_points _ _ hp)) as [z [box seg]].
      exists z. split. unfold InCell,castZ. rewrite du,ev. exact box. exact seg.
    + unfold below,sevenN. rewrite count_seven. reflexivity.
  - unfold leZ,castZ. rewrite du,ev. unfold eqZ in q. rewrite q. exact (Z.le_refl _).
Qed.

Theorem contact_law : ContactLaw.
Proof.
  split. vm_compute. reflexivity. split. vm_compute. discriminate.
  split. vm_compute. discriminate. split. vm_compute. reflexivity.
  split. discriminate. split. discriminate. intros p hp.
  destruct hp as [e|[e|[e|[e|[e|[e|[e|e]]]]]]];try contradiction;subst p.
  - exists ((-11853065795513637)%Z,(5309853556620075)%Z). split.
    + vm_compute; split; discriminate.
    + left. unfold Segment,both. split. vm_compute. reflexivity.
      unfold inRange. vm_compute. intuition discriminate.
  - exists ((-5794297782437595)%Z,(3903449331166413)%Z). split.
    + vm_compute; split; discriminate.
    + left. unfold Segment,both. split. vm_compute. reflexivity.
      unfold inRange. vm_compute. intuition discriminate.
  - exists ((3039046236626541)%Z,(1852990834243317)%Z). split.
    + vm_compute; split; discriminate.
    + left. unfold Segment,both. split. vm_compute. reflexivity.
      unfold inRange. vm_compute. intuition discriminate.
  - exists ((14495968928019555)%Z,(-806471361552237)%Z). split.
    + vm_compute; split; discriminate.
    + left. unfold Segment,both. split. vm_compute. reflexivity.
      unfold inRange. vm_compute. intuition discriminate.
  - exists ((5565669427722339)%Z,(-17635527346092795)%Z). split.
    + vm_compute; split; discriminate.
    + right. unfold Segment,both. split. vm_compute. reflexivity.
      unfold inRange. vm_compute. intuition discriminate.
  - exists ((8443052005293756)%Z,(-14443096982055948)%Z). split.
    + vm_compute; split; discriminate.
    + right. unfold Segment,both. split. vm_compute. reflexivity.
      unfold inRange. vm_compute. intuition discriminate.
  - exists ((14760064330766637)%Z,(-7434428021929077)%Z). split.
    + vm_compute; split; discriminate.
    + right. unfold Segment,both. split. vm_compute. reflexivity.
      unfold inRange. vm_compute. intuition discriminate.
Qed.

Theorem ratio_law : RatioLaw.
Proof. split;vm_compute;reflexivity. Qed.

Theorem attained_law : AttainedLaw.
Proof.
  destruct (lift_law _ _ _ _ _ contact_law) as [d [e [fit _]]].
  exists d,e,pivot5,endQ,endB. exact (conj fit ratio_law).
Qed.

Theorem budget_law : BudgetLaw.
Proof.
  intros n k hk. unfold ltZ,zz in hk.
  assert (bp:(0<bottom)%Z) by (unfold bottom;lia).
  split.
  - intros [d [e [c [a [b [h claim]]]]]].
    destruct (angle_law _ _ _ _ _ h) as [pos bound].
    unfold ltZ,zz in pos. unfold leZ,mulZ in claim,bound |- *.
    pose proof (Z.mul_le_mono_nonneg_l _ _ _ (Z.lt_le_incl _ _ bp) claim) as l.
    pose proof (Z.mul_le_mono_nonneg_l _ _ _ (Z.lt_le_incl _ _ hk) bound) as r.
    apply (proj2 (Z.mul_le_mono_pos_r _ _ _ pos)). nia.
  - intro claim. destruct attained_law as [d [e [c [a [b [h [pos eq]]]]]]].
    exists d,e,c,a,b. split. exact h.
    unfold ltZ,zz in pos. unfold leZ,mulZ in claim |- *. unfold eqZ,mulZ in eq.
    apply (proj2 (Z.mul_le_mono_pos_l _ _ _ bp)).
    pose proof (Z.mul_le_mono_nonneg_r _ _ _ (Z.lt_le_incl _ _ pos) claim) as q.
    pose proof (f_equal (fun t => (k*t)%Z) eq) as u. cbn beta in u. nia.
Qed.

Theorem refund_law : RefundLaw.
Proof. split;vm_compute;reflexivity. Qed.
