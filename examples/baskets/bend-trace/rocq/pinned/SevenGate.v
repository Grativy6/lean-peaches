From Stdlib Require Import Arith Bool ZArith Lia List.
Import ListNotations.
Require Import SunflowerGaps OneBend BentTrial GentleTurn Clearance ThreeCorners FiveCorners.

Definition five : Zed := 5%Z.
Definition nine : Zed := 9%Z.
Definition scaleA : Zed := 1000%Z.
Definition leftA : Zed := 899%Z.
Definition rightA : Zed := 910%Z.

Definition NearTurn : Spot -> Spot -> Spot -> Prop :=
fun c a b => leZ (mulZ nine (Product c a b)) (mulZ five (mag (Area c a b)))
.

Definition Pattern : nat -> nat -> Spot -> Spot -> Spot -> Prop :=
fun d e c a b => both (allP (fun p => imp (member quartet p) (CoreHit d e c a p)))
  (both (CoreHit d e c b startB) (both (CoreHit d e c b middleB) (CoreHit d e c b finishB)))
.

Definition Rows : Mask -> Prop :=
fun m => both (Inside report m (inMask chosen)) (Inside report (inMask chosen) m)
.

Definition Drop : bool -> Spot -> Field :=
fun i p => filterOn (Live i (notB i) scaleA leftA rightA) (fun r => notB (inMask (solo p) r))
.

Definition LockTest : bool -> Spot -> bool :=
fun i p => NoTriple (Pair i (notB i) scaleA leftA rightA) (Drop i p)
.

Definition Large : nat -> nat -> Spot -> Spot -> Spot -> Mask -> Prop :=
fun d e c a b m => both (Track d e c a b m) (below sevenN (hits report m))
.

Definition GraphLaw : Prop :=
allB (fun i => both (yes (LockTest i startB)) (both (yes (LockTest i middleB)) (yes (LockTest i finishB))))
.

Definition OrientationLaw : Prop :=
allN (fun d => allN (fun e => allP (fun c => allP (fun a => allP (fun b =>
  imp (FieldFit d e c a b) (imp (NearTurn c a b)
   (either (Pattern d e c a b) (Pattern d e c b a))))))))
.

Definition RosterLaw : Prop :=
allN (fun d => allN (fun e => allP (fun c => allP (fun a => allP (fun b => allM (fun m =>
  imp (Large d e c a b m) (imp (NearTurn c a b) (Rows m))))))))
.

Definition PositiveLaw : Prop :=
allN (fun d => allN (fun e => allP (fun c => allP (fun a => allP (fun b =>
  imp (FieldFit d e c a b) (ltZ zz (Product c a b)))))))
.

Theorem graph_law : GraphLaw.
Proof. intros i. destruct i;split;[vm_compute;reflexivity|split;vm_compute;reflexivity|
  vm_compute;reflexivity|split;vm_compute;reflexivity]. Qed.

Lemma direction (d:nat) (c a b:Spot) (t:Mask) (pos:positive d)
    (ha:Arm c a) (q:forall p,member quartet p -> Reach d c a p) (s:Serves d c b t) :
    Side (Ydiff c b) (-Xdiff c b)%Z t \/ Side (-Ydiff c b)%Z (Xdiff c b) t.
Proof.
  pose (x:=Xdiff c b). pose (y:=Ydiff c b).
  destruct (Z_le_gt_dec (Dot y (-x)%Z c) (Dot y (-x)%Z a)) as [ok|op].
  - left. exact (side_of_arm d c a b t y (-x)%Z pos ha q s (fun _ h=>proj1 h) ok).
  - assert (flip:forall z,Dot (-y)%Z x z=(-Dot y (-x)%Z z)%Z) by
      (intro z; unfold Dot,addZ,mulZ; nia).
    right. apply (side_of_arm d c a b t (-y)%Z x pos ha q s).
    + intros z [hz _]. change (Dot y (-x)%Z z=Dot y (-x)%Z c) in hz. rewrite !flip,hz. reflexivity.
    + rewrite !flip. lia.
Qed.


Lemma keep_any (l:Field) (okp:Spot->Spot->bool) (t:Mask) (p:Spot) (many:3<=hits l t)
    (ok:forall a b,yes (t a) -> yes (t b) -> yes (okp a b))
    (test:yes (NoTriple okp (filterOn l (fun z=>notB (inMask (solo p) z))))) : yes (t p).
Proof.
  destruct (t p) eqn:f. reflexivity.
  assert (eq:forall x, In x l -> yes (t x) -> yes (notB (inMask (solo p) x))).
  { intros x _ h. unfold yes,notB,inMask,solo.
    destruct (in_dec spotEq x [p]) as [[e|e]|]. subst x. unfold yes in h;congruence.
    contradiction. reflexivity. }
  assert (a:3 <= hits (filterOn l (fun z=>notB (inMask (solo p) z))) t).
  { rewrite (restrict_count _ _ _ eq). exact many. }
  exact (False_rect _ (eliminate (filterOn l (fun z=>notB (inMask (solo p) z))) t okp a ok test)).
Qed.

Lemma keep (i:bool) (u v:Z) (t:Mask)
    (many:3<=hits Away t) (hv:(0<v)%Z)
    (side:Side (eitherSign i u) (eitherSign (notB i) v) t)
    (arc:Arc u v scaleA leftA rightA) : Trio t.
Proof.
  assert (edge:forall p q, yes (t p) -> (yes (t q) \/ member quartet q) ->
    yes (Test i (notB i) scaleA leftA rightA p q)).
  { intros p q hp hq. apply (check_edge i (notB i) u v scaleA leftA rightA p q ltac:(unfold scaleA;lia) ltac:(lia) arc).
    exact (side p hp q hq). }
  assert (live:3<=hits (Live i (notB i) scaleA leftA rightA) t).
  { apply pool_size. exact many. intros p _ hp. apply edge. exact hp. right.
    destruct i. now left. right;right;right;now left. }
  assert (pair:forall p q, yes (t p) -> yes (t q) -> yes (Pair i (notB i) scaleA leftA rightA p q)).
  { intros p q hp hq. unfold yes,Pair,andB. apply andb_true_iff.
    split;apply edge;auto;now left. }
  assert (need:forall p,yes (LockTest i p) -> yes (t p)).
  { intro p. exact (keep_any (Live i (notB i) scaleA leftA rightA)
       (Pair i (notB i) scaleA leftA rightA) t p live pair). }
  destruct (graph_law i) as [a [b c]]. exact (conj (need _ a) (conj (need _ b) (need _ c))).
Qed.

Lemma arc_bound (x y z w:Z) (hx:(0<x)%Z) (hz:(0<z)%Z)
    (sq:(-149*x<=640*y /\ 5*y<= -x)%Z) (st:(-3*z<=w /\ 395*w<=439*z)%Z)
    (near:(9*(x*z+y*w)<=5*Z.abs (x*w-y*z))%Z) : Arc w z scaleA leftA rightA.
Proof.
  pose proof (Z.mul_pos_pos (32*(-y)-6*x) z ltac:(lia) hz) as h.
  pose proof (Z.mul_nonneg_nonneg (w+3*z) (5*x+9*y) ltac:(lia) ltac:(lia)) as l.
  assert (neg:(-(5*(x*w-y*z))<9*(x*z+y*w))%Z) by nia.
  assert (val:(9*(x*z+y*w)<=5*(x*w-y*z))%Z) by lia.
  assert (good:(100*z<91*w)%Z).
  { destruct (Z_lt_ge_dec (100*z) (91*w)) as [k|k]. exact k.
    pose proof (Z.mul_nonneg_nonneg (100*z-91*w) (5*x-9*y) ltac:(lia) ltac:(lia)) as pp.
    pose proof (Z.mul_pos_pos (319*x+1355*y) z ltac:(lia) hz). nia. }
  unfold Arc,both,ltZ,leZ,zz,mulZ,scaleA,leftA,rightA. lia.
Qed.

Lemma forwards (x y z w:Z) (t:Mask) (hx:(0<x)%Z) (hz:(0<z)%Z)
    (sq:(-149*x<=640*y /\ 5*y<= -x)%Z) (many:3<=hits Away t)
    (edge:Side w (-z)%Z t \/ Side (-w)%Z z t)
    (near:(9*(x*z+y*w)<=5*Z.abs (x*w-y*z))%Z) : Trio t.
Proof.
  pose proof (arc_bound _ _ _ _ hx hz sq (second_slope z w t hz many edge) near) as arc.
  destruct edge as [a|a].
  - exact (keep true w z t many hz a arc).
  - exact (keep false w z t many hz a arc).
Qed.

Lemma orderedNear (d e:nat) (c a b:Spot) (ord:Ordered d e c a b)
    (near:NearTurn c a b) : Pattern d e c a b.
Proof.
  destruct ord as [pos [small [ha [hb [Q [t [sv many]]]]]]].
  pose proof (loosen _ _ _ _ _ small sv) as relaxed.
  assert (q:forall p,member quartet p -> Reach d c a p)
    by (intros p hp; exact (outwards _ _ _ _ _ small (Q p hp))).
  assert (role:Role d c a b) by exact (conj pos (conj ha (conj hb
    (conj q (ex_intro _ t (conj relaxed many)))))).
  pose proof (common_side_law _ _ _ _ role) as sg.
  pose proof (direction d c a b t pos ha q relaxed) as edge.
  pose proof (first_slope _ _ _ pos q) as sq.
  pose (x:=Xdiff c a). pose (y:=Ydiff c a). pose (z:=Xdiff c b). pose (w:=Ydiff c b).
  change (0<x*z)%Z in sg.
  change (9*(x*z+y*w)<=5*Z.abs (x*w-y*z))%Z in near.
  change ((0<x -> -149*x<=640*y /\ 5*y<= -x) /\
    (x<0 -> -149*(-x)<=640*(-y) /\ 5*(-y)<= -(-x)))%Z in sq.
  change (Side w (-z)%Z t \/ Side (-w)%Z z t) in edge.
  enough (T:Trio t).
  { destruct T as [s [m f]]. exact (conj Q (conj (sv _ s) (conj (sv _ m) (sv _ f)))). }
  destruct (Z_lt_ge_dec 0 x) as [hx|hx].
  - assert (hz:(0<z)%Z) by nia.
    exact (forwards _ _ _ _ _ hx hz (proj1 sq hx) many edge near).
  - assert (hz:(0< -z)%Z) by nia. assert (h:(x<0)%Z) by nia.
    assert (alt:Side (-w)%Z (-(-z))%Z t \/ Side (-(-w))%Z (-z)%Z t).
    { rewrite !Z.opp_involutive. now destruct edge;auto. }
    apply (forwards (-x) (-y) (-z) (-w) t ltac:(lia) hz (proj2 sq h) many alt).
    now rewrite !Z.mul_opp_opp.
Qed.

Theorem orientation_law : OrientationLaw.
Proof.
  intros d e c a b h near. destruct (assignment_law _ _ _ _ _ h) as [q|q].
  - left. exact (orderedNear _ _ _ _ _ q near).
  - right. apply (orderedNear _ _ _ _ _ q).
    destruct (FiveCorners.swap c a b) as [p r]. unfold NearTurn. now rewrite p,r.
Qed.

Lemma relax (d e:nat) (c a b:Spot) (m:Mask) (tr:Track d e c a b m) : Trace 1 d c a b m.
Proof.
  destruct tr as [pos [small [ha [hb hit]]]].
  split. exact pos. split. exact ha. split. exact hb.
  intros p hp. destruct (hit p hp) as [z [[x y] seg]].
  exists z. split. 2:exact seg.
  unfold Cell,both,Within,leZ,castZ,prod,yesN. unfold leZ,castZ in x,y. unfold below in small.
  split;lia.
Qed.

Theorem positive_law : PositiveLaw.
Proof.
  intros d e c a b [m [tr many]].
  exact (proj1 (GentleTurn.lower_law d c a b
    (ex_intro _ m (conj (relax d e c a b m tr) many)))).
Qed.

Lemma named (d e:nat) (c a b:Spot) (patt:Pattern d e c a b)
    (p:Spot) (hp:yes (inMask GentleTurn.chosen p)) :
    CoreHit d e c a p \/ CoreHit d e c b p.
Proof.
  apply in_points in hp. unfold GentleTurn.chosen in hp.
  apply in_app_or in hp. destruct hp as [q|r]. left. exact (proj1 patt p q).
  destruct patt as [_ [s [m f]]]. right.
  destruct r as [u|[u|[u|u]]];try contradiction;subst p;assumption.
Qed.

Theorem roster_law : RosterLaw.
Proof.
  intros d e c a b m [tr many] near.
  pose proof (orientation_law d e c a b (ex_intro _ m (conj tr many)) near) as h.
  assert (jt:Track d e c a b (Joint m (inMask GentleTurn.chosen))).
  { destruct tr as [pos [small [ha [hb ok]]]].
    split. exact pos. split. exact small. split. exact ha. split. exact hb.
    intros p j. unfold yes,Joint,orB in j. apply orb_true_iff in j. destruct j as [l|r]. exact (ok p l).
    assert (good:CoreHit d e c a p \/ CoreHit d e c b p).
    { destruct h as [t|t]. exact (named _ _ _ _ _ t p r). now apply or_comm, (named _ _ _ _ _ t p r). }
    destruct good as [[z [e1 e2]]|[z [e1 e2]]];exists z;split;auto;[now left|now right]. }
  pose proof (round_cap _ (OneBend.extension_law 1 _
     (ex_intro _ d (ex_intro _ c (ex_intro _ a (ex_intro _ b (relax _ _ _ _ _ _ jt))))))) as cap.
  assert (hm:Inside report m (Joint m (inMask GentleTurn.chosen))).
  { intros p _ hp. unfold yes,Joint,orB. apply orb_true_iff. now left. }
  assert (hc:Inside report (inMask GentleTurn.chosen) (Joint m (inMask GentleTurn.chosen))).
  { intros p _ hp. unfold yes,Joint,orB. apply orb_true_iff. now right. }
  pose proof (reverse_inside _ _ _ hm (Nat.le_trans _ _ _ cap many)) as inc.
  assert (n:7<=hits report (inMask GentleTurn.chosen)) by (rewrite count_seven;exact (Nat.le_refl 7)).
  pose proof (reverse_inside _ _ _ hc (Nat.le_trans _ _ _ cap n)) as incc.
  exact (conj (fun p e0 h0=>incc p e0 (hm p e0 h0)) (fun p e0 h0=>inc p e0 (hc p e0 h0))).
Qed.
