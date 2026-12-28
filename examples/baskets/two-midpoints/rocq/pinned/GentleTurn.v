From Stdlib Require Import Arith Bool ZArith Lia List.
Import ListNotations.
Require Import SunflowerGaps OneBend BentTrial.

Definition filterOn (l:Field) (m:Mask) := filter m l.
Definition allB (P:bool->Prop) := forall b,P b.
Definition someB (P:bool->Prop) := exists b,P b.
Definition eitherSign (b:bool) (z:Zed) := if b then z else (-z)%Z.
Definition tag (b:bool) (p q:Spot) := if b then p else q.
Definition ltZ (x y:Zed) := (x<y)%Z.
Definition strict (x y:Zed) := Z.ltb x y.
Definition west : Spot := ((-510)%Z,228%Z).
Definition east : Spot := (623%Z,(-35)%Z).
Definition northQ : Spot := (131%Z,80%Z).
Definition steep : Zed := 1317%Z.
Definition slope : Zed := 395%Z.
Definition tripleSlope : Zed := 3%Z.
Definition kappa : Zed := 339815%Z.
Definition rho : Zed := 187389%Z.
Definition sevenN : nat := 7.
Definition threeN : nat := 3.
Definition farLeft : Zed := (-509)%Z.
Definition farRight : Zed := 622%Z.
Definition whole : Zed := 1%Z.

Definition Reach : nat -> Spot -> Spot -> Spot -> Prop :=
fun d c a p => someP (fun z => both (Cell yesN d p z) (Segment c a z))
.

Definition Serves : nat -> Spot -> Spot -> Mask -> Prop :=
fun d c a s => allP (fun p => imp (yes (s p)) (Reach d c a p))
.

Definition Away : Field :=
filterOn report (fun p => notB (inMask quartet p))
.

Definition Role : nat -> Spot -> Spot -> Spot -> Prop :=
fun d c a b => both (positive d) (both (Arm c a) (both (Arm c b)
  (both (allP (fun p => imp (member quartet p) (Reach d c a p)))
    (someM (fun t => both (Serves d c b t) (below threeN (hits Away t)))))))
.

Definition Seven : nat -> Spot -> Spot -> Spot -> Prop :=
fun d c a b => someM (fun m => both (Trace yesN d c a b m) (below sevenN (hits report m)))
.

Definition Side : Zed -> Zed -> Mask -> Prop :=
fun u v t => allP (fun p => imp (yes (t p))
  (allP (fun q => imp (either (yes (t q)) (member quartet q)) (LowerEdge yesN u v p q))))
.

Definition Outer : Mask :=
fun p => orB (smaller (xx p) farLeft) (smaller farRight (xx p))
.

Definition Bias : bool -> Zed -> Zed :=
fun s x => subZ (eitherSign s x) whole
.

Definition Test : bool -> bool -> Zed -> Zed -> Zed -> Spot -> Spot -> bool :=
fun i j r g h p q =>
  orB (smaller (addZ (mulZ r (Bias i (Xdiff q p))) (mulZ g (Bias j (Ydiff q p)))) zz)
      (strict (addZ (mulZ r (Bias i (Xdiff q p))) (mulZ h (Bias j (Ydiff q p)))) zz)
.

Definition Live : bool -> bool -> Zed -> Zed -> Zed -> Field :=
fun i j r g h => filterOn Away (fun p => Test i j r g h p (tag i west east))
.

Definition Pair : bool -> bool -> Zed -> Zed -> Zed -> Spot -> Spot -> bool :=
fun i j r g h p q => andB (Test i j r g h p q) (Test i j r g h q p)
.

Definition NoTriple : (Spot -> Spot -> bool) -> Field -> bool :=
fun ok xs => allLater (fun p =>
  allLater (fun q l => orB (notB (ok p q))
    (every l (fun z => notB (andB (ok p z) (ok q z)))))) xs
.

Definition EmptyTriangle : bool -> bool -> Zed -> Zed -> Zed -> bool :=
fun i j r g h => NoTriple (Pair i j r g h) (Live i j r g h)
.

Definition Arc : Zed -> Zed -> Zed -> Zed -> Zed -> Prop :=
fun u v r g h => both (ltZ zz u)
    (both (leZ (mulZ g u) (mulZ r v)) (ltZ (mulZ r v) (mulZ h u)))
.

Definition SplitSweep : bool -> bool :=
fun i => andB (EmptyTriangle i i tripleSlope zz whole)
  (andB (EmptyTriangle i (notB i) steep zz slope)
    (andB (EmptyTriangle i (notB i) steep slope (double slope))
          (EmptyTriangle i (notB i) steep (double slope) (addZ (double slope) slope))))
.

Definition Product : Spot -> Spot -> Spot -> Zed :=
fun c a b => addZ (mulZ (Xdiff c a) (Xdiff c b)) (mulZ (Ydiff c a) (Ydiff c b))
.

Definition AtLeast : Spot -> Spot -> Spot -> Prop :=
fun c a b => both (ltZ zz (Product c a b))
  (leZ (mulZ rho (mag (Area c a b))) (mulZ kappa (Product c a b)))
.

Definition Equality : Spot -> Spot -> Spot -> Prop :=
fun c a b => both (ltZ zz (Product c a b))
  (eqZ (mulZ rho (mag (Area c a b))) (mulZ kappa (Product c a b)))
.

Definition OrderLaw : Prop :=
allN (fun d => allP (fun c => allP (fun a => allP (fun b => 
  imp (Seven d c a b) (either (Role d c a b) (Role d c b a))))))
.

Definition CommonSideLaw : Prop :=
allN (fun d => allP (fun c => allP (fun a => allP (fun b => 
  imp (Role d c a b) (ltZ zz (mulZ (Xdiff c a) (Xdiff c b)))))))
.

Definition IntervalLaw : Prop :=
allZ (fun r => allZ (fun g => allZ (fun h => allZ (fun u => allZ (fun v => allZ (fun x => allZ (fun y => 
  imp (Arc u v r g h) (imp (ltZ zz r) (imp (leZ (addZ (mulZ u x) (mulZ v y)) zz)
  (either (leZ (addZ (mulZ r x) (mulZ g y)) zz) (ltZ (addZ (mulZ r x) (mulZ h y)) zz)))))))))))
.

Definition SweepLaw : Prop :=
allB (fun i => 
  yes (SplitSweep i))
.

Definition EdgeLaw : Prop :=
allN (fun d => allP (fun c => allP (fun a => allP (fun b => 
  imp (Role d c a b) (someM (fun t => both (below threeN (hits Away t))
   (either (Side (Ydiff c b) (negZ (Xdiff c b)) t) (Side (negZ (Ydiff c b)) (Xdiff c b) t))))))))
.

Definition LowerLaw : Prop :=
allN (fun d => allP (fun c => allP (fun a => allP (fun b => 
  imp (Seven d c a b) (AtLeast c a b)))))
.

Definition SharpLaw : Prop :=
someN (fun d => someP (fun c => someP (fun a => someP (fun b =>
  both (Seven d c a b) (Equality c a b)))))
.

Lemma assign (d:nat) (c a b:Spot) (m:Mask) (h:Trace 1 d c a b m) (l:Field) :
  exists s t, Serves d c a s /\ Serves d c b t /\ Inside l m (Joint s t).
Proof.
  induction l as [|p l ih].
  - exists (fun _=>false),(fun _=>false). split.
    + intros q e. discriminate.
    + split. intros q e. discriminate. intros q hq. contradiction.
  - destruct ih as [s [t [sa [tb sub]]]].
    destruct (m p) eqn:e.
    + destruct (proj2 (proj2 (proj2 h)) p e) as [z [cell [leftArm|rightArm]]].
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

Lemma lineOf (d:nat) (c a:Spot) (s:Mask)
  (pos:positive d) (arm:Arm c a) (served:Serves d c a s) : OneLine 1 s.
Proof.
  destruct (arm_law 1 d c a pos arm) as [u [v [h [g sub]]]].
  exists u,v,h. split. exact g. intros p hp.
  destruct (served p hp) as [z [box seg]].
  exact (sub p (box_law _ _ _ _ _ _ _ box (proj1 seg))).
Qed.

Lemma reverse_inside (l:Field) (s t:Mask)
  (inside:Inside l s t) (ord:hits l t <= hits l s) : Inside l t s.
Proof.
  induction l as [|p r ih]. intros z hz. contradiction.
  assert (sub:Inside r s t) by (intros z hz; exact (inside z (or_intror hz))).
  pose proof (inclusion_law r s t sub) as small. unfold below in small.
  assert (hp:s p=t p).
  { specialize (inside p (or_introl eq_refl)). unfold yes,imp in inside.
    unfold hits in ord,small. cbn [filter] in ord.
    destruct (s p),(t p); simpl in *; congruence || lia. }
  unfold hits in ord. cbn [filter] in ord. rewrite hp in ord.
  assert (sm:hits r t<=hits r s) by (unfold hits; destruct (t p); simpl in ord; lia).
  intros z [e|hz]. subst z. now rewrite hp. exact (ih sub sm z hz).
Qed.

Lemma subtract_key (l:Field) (m s t k:Mask) (sub:Inside l s k)
  (bothHit: Inside l m (Joint s t)) :
  hits l m <= hits l k + hits (filterOn l (fun p => notB (k p))) t.
Proof.
  induction l as [|p r ih]. reflexivity.
  specialize (ih (fun z hz=>sub z (or_intror hz)) (fun z hz=>bothHit z (or_intror hz))).
  specialize (sub p (or_introl eq_refl)). specialize (bothHit p (or_introl eq_refl)).
  unfold imp,yes,Joint,orB in sub,bothHit. unfold hits,filterOn in *.
  cbn [filter]. unfold notB in *. destruct (k p) eqn:kp; cbn [negb filter];
    destruct (s p),(t p),(m p); simpl in *; try lia; intuition discriminate.
Qed.

Lemma pay (i j k:nat) (h:i<=j+k) (e:j=4) (big:7<=i) : 3<=k.
Proof. lia. Qed.

Lemma group_role (d:nat) (c a b:Spot) (m s t:Mask)
  (pos:positive d) (ha:Arm c a) (hb:Arm c b)
  (sa:Serves d c a s) (tb:Serves d c b t) (cov:Inside report m (Joint s t))
  (big:7<=hits report m) (hs:4<=hits report s) : Role d c a b.
Proof.
  assert (sub : Inside report s (inMask quartet)).
  { destruct (scarce s (lineOf d c a s pos ha sa)) as [bad|ok].
    unfold below in bad. lia. exact ok. }
  pose proof (reverse_inside _ _ _ sub ltac:(rewrite marked;exact hs)) as rev.
  assert (inc:every quartet (inMask report)=true) by (vm_compute; reflexivity).
  split. exact pos. split. exact ha. split. exact hb. split.
  - intros p hp. apply sa. apply rev.
    + apply in_points. exact (proj1 (forallb_forall _ _) inc p hp).
    + unfold yes,inMask. destruct (in_dec spotEq p quartet). reflexivity. contradiction.
  - exists t. split. exact tb.
    pose proof (subtract_key _ _ _ _ _ sub cov) as h.
    exact (pay _ _ _ h marked big).
Qed.

Lemma more (i j k n m:nat) (cnt:i+j=k+n) (le:m<=i) (big:7<=m) (lt:4>k) : 4<=n.
Proof. lia. Qed.

Lemma arrange (l:Field) (m s t:Mask) (r k:Prop)
    (cov:Inside l m (Joint s t)) (big:7<=hits l m)
    (first:4<=hits l s -> r)
    (second:Inside l m (Joint t s) -> 4<=hits l t -> k) : r \/ k.
Proof.
  destruct (Nat.le_gt_cases 4 (hits l s)) as [ge|lt].
  - left. exact (first ge).
  - right. pose proof (accounting_law l s t) as cnt.
    pose proof (inclusion_law _ _ _ cov) as le. unfold same,plus in cnt. unfold below in le.
    apply second.
    + intros p hp hm. unfold Joint,orB. rewrite orb_comm. exact (cov p hp hm).
    + exact (more _ _ _ _ _ cnt le big lt).
Qed.

Theorem order_law : OrderLaw.
Proof.
  intros d c a b [m [tr big]]. destruct (assign _ _ _ _ _ tr report) as [s [t [sa [tb cov]]]].
  destruct tr as [pos [ha [hb _]]].
  exact (arrange report m s t _ _ cov big
    (group_role d c a b m s t pos ha hb sa tb cov big)
    (fun rev => group_role d c b a m t s pos hb ha tb sa rev big)).
Qed.

Lemma restrict_count (l:Field) (t k:Mask) (h:forall p, In p l -> yes (t p) -> yes (k p)) :
  hits (filterOn l k) t = hits l t.
Proof.
  unfold hits,filterOn. induction l as [|p r ih]. reflexivity.
  specialize (ih (fun q hq => h q (or_intror hq))).
  cbn [filter]. destruct (k p) eqn:e; cbn [filter].
  - destruct (t p); simpl; now rewrite ih.
  - destruct (t p) eqn:g. specialize (h p (or_introl eq_refl) g). unfold yes in h. congruence. exact ih.
Qed.

Lemma pick_b (x y:bool) : {x=true /\ y=false}+{~(x=true /\ y=false)}.
Proof. destruct x,y; solve [left;split;reflexivity|right;intuition discriminate]. Qed.

Lemma between (d:nat) (c b:Spot) (t:Mask) (pos:positive d)
    (arm:Arm c b) (sv:Serves d c b t) (many:3<=hits Away t) :
    exists p, yes (t p) /\ (-509 < xx p < 622)%Z.
Proof.
  destruct (find_or_all Away (fun p => t p=true /\ Outer p=false)
    (fun p=> pick_b (t p) (Outer p))) as [[p [_ [hp ho]]]|no].
  - exists p. split. exact hp. unfold Outer,smaller,orB,farLeft,farRight in ho.
    apply orb_false_iff in ho as [h1 h2]. apply Z.leb_gt in h1,h2. lia.
  - assert (sub:forall p,In p Away -> yes (t p) -> yes (Outer p)).
    { intros p hp h. unfold yes. destruct (Outer p) eqn:g. reflexivity.
      exfalso. apply (no p hp). exact (conj h g). }
    assert (check : yes (Scan 1 0 (filterOn Away Outer))) by (vm_compute;reflexivity).
    pose proof (single_law 1 _ _ _ (bound_law 1 0 _ check) (lineOf d c b t pos arm sv)) as le.
    rewrite (restrict_count Away t Outer sub) in le.
    exact (False_rect _ (Nat.lt_irrefl 2 (Nat.le_trans _ _ _ many le))).
Qed.

Lemma x_range (d:nat) (c a p:Spot) (h:Reach d c a p) :
    ((xx c <= xx a -> 2*xx c <= Z.of_nat d*(2*xx p+1)) /\
     (xx a <= xx c -> Z.of_nat d*(2*xx p-1) <= 2*xx c))%Z.
Proof.
  destruct h as [z [[cell _] [_ [hx _]]]].
  unfold Within,leZ,mag,double,subZ,castZ,mulZ,prod in cell. rewrite Nat.mul_1_l in cell.
  apply Z.abs_le in cell. unfold inRange in hx. nia.
Qed.

Theorem common_side_law : CommonSideLaw.
Proof.
  intros d c a b [pos [_ [hb [q [t [sv many]]]]]].
  destruct (between _ _ _ _ pos hb sv many) as [p [hp limits]].
  pose proof (x_range _ _ _ _ (q west (or_introl eq_refl))) as westX.
  pose proof (x_range _ _ _ _ (q east (or_intror (or_intror (or_intror (or_introl eq_refl)))))) as eastX.
  pose proof (x_range _ _ _ _ (sv p hp)) as midX.
  change ((xx c <= xx a -> 2*xx c <= Z.of_nat d*(2*(-510)+1)) /\
     (xx a <= xx c -> Z.of_nat d*(2*(-510)-1) <= 2*xx c))%Z in westX.
  change ((xx c <= xx a -> 2*xx c <= Z.of_nat d*(2*623+1)) /\
     (xx a <= xx c -> Z.of_nat d*(2*623-1) <= 2*xx c))%Z in eastX.
  unfold positive in pos. unfold ltZ,zz,mulZ,Xdiff,subZ.
  destruct westX. destruct eastX. destruct midX.
  destruct (Z_le_gt_dec (xx a) (xx c)); nia.
Qed.

Theorem interval_law : IntervalLaw.
Proof.
  intros r g h u v x y [hu [lo hi]] hr le.
  unfold leZ,ltZ,addZ,mulZ,zz in *.
  destruct (Z_le_gt_dec 0 y) as [hy|hy].
  - left. apply (proj2 (Z.mul_le_mono_pos_l _ _ u hu)).
    pose proof (Z.mul_le_mono_nonneg_r _ _ _ hy lo).
    pose proof (Z.mul_le_mono_nonneg_l _ _ _ (Z.lt_le_incl _ _ hr) le).
    nia.
  - right. apply (proj2 (Z.mul_lt_mono_pos_l u _ _ hu)).
    pose proof (Z.mul_lt_mono_pos_r (-y) (r*v) (h*u) ltac:(lia)) as m.
    pose proof (proj1 m hi).
    pose proof (Z.mul_le_mono_nonneg_l _ _ _ (Z.lt_le_incl _ _ hr) le).
    nia.
Qed.

Theorem sweep_law : SweepLaw.
Proof. intros []; vm_compute; reflexivity. Qed.

Lemma side_of_arm (d:nat) (c a b:Spot) (t:Mask) (u v:Zed)
    (pos:positive d) (ha:Arm c a)
    (q:forall p,member quartet p -> Reach d c a p) (s:Serves d c b t)
    (equal:forall z,Segment c b z -> Dot u v z = Dot u v c)
    (side:(Dot u v c <= Dot u v a)%Z) : Side u v t.
Proof.
  intros p hp r hr. destruct (s p hp) as [x [bx sx]].
  destruct hr as [tr|qr].
  - destruct (s r tr) as [y [byy sy]]. apply (projected 1 d p x r y u v pos bx byy).
    rewrite (equal x sx),(equal y sy). lia.
  - destruct (q r qr) as [y [byy sy]]. apply (projected 1 d p x r y u v pos bx byy).
    rewrite (equal x sx). exact (half_plane_law _ _ _ _ _ ha sy side).
Qed.

Theorem edge_law : EdgeLaw.
Proof.
  intros d c a b [pos [ha [_ [q [t [s many]]]]]].
  exists t. split. exact many.
  pose (x:=Xdiff c b). pose (y:=Ydiff c b).
  destruct (Z_le_gt_dec (Dot y (-x)%Z c) (Dot y (-x)%Z a)) as [ok|op].
  - left. exact (side_of_arm d c a b t y (-x)%Z pos ha q s (fun _ h=>proj1 h) ok).
  - assert (flip:forall z,Dot (-y)%Z x z=(-Dot y (-x)%Z z)%Z) by
      (intro z; unfold Dot,addZ,mulZ; nia).
    right. apply (side_of_arm d c a b t (-y)%Z x pos ha q s).
    + intros z [hz _]. change (Dot y (-x)%Z z=Dot y (-x)%Z c) in hz. rewrite !flip,hz. reflexivity.
    + rewrite !flip. lia.
Qed.

Lemma never (l:Field) (t:Mask) (h:forall z, In z l -> t z<>true) :
  hits l t=0.
Proof.
  induction l as [|z r ih]. reflexivity.
  unfold hits. cbn [filter]. destruct (t z) eqn:e.
  - exfalso. exact (h z (or_introl eq_refl) e).
  - apply ih. intros p hp. exact (h p (or_intror hp)).
Qed.

Lemma triple_free (l:Field) (t:Mask) (ok:Spot->Spot->bool)
    (test : allLater (fun p => allLater (fun q r =>
        orB (notB (ok p q)) (every r (fun z => notB (andB (ok p z) (ok q z)))))) l = true)
    (compat : forall p q, yes (t p) -> yes (t q) -> yes (ok p q)) :
    hits l t <= 2.
Proof.
  induction l as [|p l ih]. exact (Nat.le_0_l _).
  cbn [allLater] in test. apply andb_true_iff in test as [first after].
  destruct (t p) eqn:hp.
  - enough (small:hits l t<=1) by (unfold hits in *; cbn [filter]; rewrite hp; simpl;lia).
    clear after ih. induction l as [|q l ih]. exact (Nat.le_0_l _).
    cbn [allLater] in first. apply andb_true_iff in first as [rule next].
    unfold hits. cbn [filter]. destruct (t q) eqn:hq.
    + unfold orB,notB in rule. rewrite (compat p q hp hq) in rule.
      cbn [negb orb] in rule.
      assert (none:forall z, In z l -> t z<>true).
      { intros z hz hit. pose proof (proj1 (forallb_forall _ _) rule z hz) as r.
        unfold andB in r. rewrite (compat p z hp hit),(compat q z hq hit) in r. discriminate. }
      pose proof (never _ _ none) as e. unfold hits in e. simpl. lia.
    + exact (ih next).
  - unfold hits. cbn [filter]. rewrite hp. exact (ih after).
Qed.

Lemma check_edge (i j:bool) (u v r g h:Zed) (p q:Spot)
    (hr:(0<r)%Z) (hv:(0<=v)%Z) (arc:Arc u v r g h)
    (le:LowerEdge 1 (eitherSign i u) (eitherSign j v) p q) :
    yes (Test i j r g h p q).
Proof.
  assert (hu : (0<u)%Z) by exact (proj1 arc).
  assert (initial: leZ (addZ (mulZ u (Bias i (Xdiff q p))) (mulZ v (Bias j (Ydiff q p)))) zz).
  { unfold LowerEdge,leZ,Dot,Norm,addZ,mulZ,mag,castZ in le.
    unfold leZ,Bias,whole,Xdiff,Ydiff,zz,subZ,addZ,mulZ.
    destruct i,j; cbn [eitherSign] in *; rewrite ?Z.abs_opp, !Z.abs_eq in le by lia; nia. }
  pose proof (interval_law r g h u v _ _ arc hr initial) as ok.
  unfold yes,Test,orB,smaller,strict. apply orb_true_iff.
  destruct ok as [a|b]. left. now apply Z.leb_le. right. now apply Z.ltb_lt.
Qed.

Lemma eliminate (l:Field) (t:Mask) (ok:Spot->Spot->bool)
    (many:3<=hits l t)
    (compat:forall p q,yes (t p) -> yes (t q) -> yes (ok p q))
    (test:yes (NoTriple ok l)) : False.
Proof.
  unfold yes,NoTriple in test.
  pose proof (triple_free _ _ _ test compat) as le.
  exact (Nat.lt_irrefl 2 (Nat.le_trans _ _ _ many le)).
Qed.

Lemma pool_size (t:Mask) (i j:bool) (r g h:Zed)
    (many:3<=hits Away t)
    (ok:forall p, In p Away -> yes (t p) -> yes (Test i j r g h p (tag i west east))) :
    3 <= hits (Live i j r g h) t.
Proof. unfold Live. rewrite (restrict_count _ _ _ ok). exact many. Qed.

Lemma block (t:Mask) (i j:bool) (u v r g h:Zed)
    (many:3<=hits Away t) (hr:(0<r)%Z) (hv:(0<=v)%Z)
    (side:Side (eitherSign i u) (eitherSign j v) t)
    (tested:yes (NoTriple (Pair i j r g h) (Live i j r g h))) : ~ Arc u v r g h.
Proof.
  intro arc.
  assert (live:forall p, In p Away -> yes (t p) -> yes (Test i j r g h p (tag i west east))).
  { intros p _ hp. apply (check_edge i j u v r g h p _ hr hv arc).
    apply side. exact hp. right. destruct i.
    - now left.
    - right; right; right; now left. }
  assert (compat:forall p q, yes (t p) -> yes (t q) -> yes (Pair i j r g h p q)).
  { intros p q hp hq. unfold yes,Pair,andB. apply andb_true_iff.
    split; apply (check_edge i j u v r g h _ _ hr hv arc); apply side; auto; now left. }
  exact (eliminate (Live i j r g h) t (Pair i j r g h)
      (pool_size t i j r g h many live) compat tested).
Qed.

Lemma gate0 (i:bool) : yes (NoTriple (Pair i i tripleSlope zz whole) (Live i i tripleSlope zz whole)).
Proof. destruct i;vm_compute;reflexivity. Qed.

Lemma gate1 (i:bool) : yes (NoTriple (Pair i (notB i) steep zz slope) (Live i (notB i) steep zz slope)).
Proof. destruct i;vm_compute;reflexivity. Qed.

Lemma gate2 (i:bool) : yes (NoTriple (Pair i (notB i) steep slope (double slope)) (Live i (notB i) steep slope (double slope))).
Proof. destruct i;vm_compute;reflexivity. Qed.

Lemma gate3 (i:bool) : yes (NoTriple (Pair i (notB i) steep (double slope) (addZ (double slope) slope)) (Live i (notB i) steep (double slope) (addZ (double slope) slope))).
Proof. destruct i;vm_compute;reflexivity. Qed.

Lemma cut_shallow (t:Mask) (x y:Zed) (i:bool) (hx:(0<x)%Z) (many:3<=hits Away t)
   (s:Side (eitherSign i y) (eitherSign (notB i) x) t) :
   (395*y <= 439*x)%Z.
Proof.
  destruct (Z_le_gt_dec (395*y) (439*x)) as [ok|bad]. exact ok.
  assert (stop:forall g h, yes (NoTriple (Pair i (notB i) steep g h) (Live i (notB i) steep g h)) -> ~Arc y x steep g h).
  { intros g h tested.
    exact (block t i (notB i) y x steep g h many ltac:(unfold steep;lia) ltac:(lia) s tested). }
  pose proof (stop _ _ (gate1 i)) as e1.
  pose proof (stop _ _ (gate2 i)) as e2.
  pose proof (stop _ _ (gate3 i)) as e3.
  unfold Arc,both,ltZ,leZ,zz,steep,slope,double,addZ,mulZ in e1,e2,e3. lia.
Qed.

Lemma cut_steep (t:Mask) (x y:Zed) (i:bool) (hx:(0<x)%Z) (many:3<=hits Away t)
  (s:Side (eitherSign i (-y)%Z) (eitherSign i x) t) : (-3*x <= y)%Z.
Proof.
  pose proof (gate0 i) as tested.
  pose proof (block t i i (-y)%Z x tripleSlope zz whole many
       ltac:(unfold tripleSlope;lia) ltac:(lia) s tested) as stop.
  unfold Arc,both,ltZ,leZ,zz,tripleSlope,whole,mulZ in stop. lia.
Qed.

Lemma second_slope (x y:Zed) (t:Mask) (hx:(0<x)%Z) (many:3<=hits Away t)
    (e:Side y (-x)%Z t \/ Side (-y)%Z x t) : (-3*x <= y /\ 395*y <= 439*x)%Z.
Proof.
  split; destruct e as [s|s].
  - apply (cut_steep t x y false hx many). cbn [eitherSign]. now rewrite Z.opp_involutive.
  - exact (cut_steep t x y true hx many s).
  - exact (cut_shallow t x y true hx many s).
  - exact (cut_shallow t x y false hx many s).
Qed.

Lemma along (d:nat) (c a p q:Spot) (pos:positive d)
    (rp:Reach d c a p) (rq:Reach d c a q) :
    LowerEdge 1 (Ydiff c a) (-Xdiff c a)%Z p q.
Proof.
  destruct rp as [z [hz [iz _]]], rq as [r [hr [ir _]]].
  apply (projected 1 d p z q r _ _ pos hz hr).
  unfold OnLine,eqZ,negZ in iz,ir. rewrite iz,ir. lia.
Qed.

Lemma first_slope (d:nat) (c a:Spot) (pos:positive d)
    (q:forall p, member quartet p -> Reach d c a p) :
    let x:=Xdiff c a in let y:=Ydiff c a in
    ((0<x -> -149*x <= 640*y /\ 5*y <= -x) /\
    (x<0 -> -149*(-x) <= 640*(-y) /\ 5*(-y) <= -(-x)))%Z.
Proof.
  pose proof (q west (or_introl eq_refl)) as w.
  pose proof (q east (or_intror (or_intror (or_intror (or_introl eq_refl))))) as e.
  pose proof (q northQ (or_intror (or_intror (or_introl eq_refl)))) as n.
  pose proof (along _ _ _ _ _ pos w n) as wn. pose proof (along _ _ _ _ _ pos n w) as nw.
  pose proof (along _ _ _ _ _ pos e w) as ew. pose proof (along _ _ _ _ _ pos w e) as we.
  unfold LowerEdge,leZ,Dot,Norm,addZ,mulZ,mag,castZ,xx,yy,west,east,northQ in wn,nw,ew,we.
  cbn [fst snd] in wn,nw,ew,we. lia.
Qed.

Lemma trade (x y z w:Z) (xpos:(0<x)%Z) (zpos:(0<z)%Z)
    (sq:(-149*x <= 640*y /\ 5*y <= -x)%Z) (st:(-3*z <= w /\ 395*w <= 439*z)%Z) :
    (0 < x*z+y*w /\ 187389*Z.abs (x*w-y*z) <= 339815*(x*z+y*w))%Z.
Proof.
  assert (L : (187389*(x*w-y*z) <= 339815*(x*z+y*w))%Z).
  { assert (h:(395*(339815*(x*z+y*w)-187389*(x*w-y*z)) =
       (439*z-395*w)*(187389*x-339815*y)+348746*((640*y+149*x)*z))%Z) by ring.
    pose proof (Z.mul_nonneg_nonneg (439*z-395*w) (187389*x-339815*y) ltac:(lia) ltac:(lia)).
    pose proof (Z.mul_nonneg_nonneg (640*y+149*x) z ltac:(lia) ltac:(lia)).
    lia. }
  assert (R : (-339815*(x*z+y*w)<187389*(x*w-y*z))%Z).
  { assert (h:(339815*(x*z+y*w)+187389*(x*w-y*z) =
       (w+3*z)*(187389*x+339815*y)+(-222352*x-1206834*y)*z)%Z) by ring.
    pose proof (Z.mul_nonneg_nonneg (w+3*z) (187389*x+339815*y) ltac:(lia) ltac:(lia)).
    pose proof (Z.mul_pos_pos (-222352*x-1206834*y) z ltac:(lia) zpos).
    lia. }
  lia.
Qed.

Lemma ordered (d:nat) (c a b:Spot) (role:Role d c a b) : AtLeast c a b.
Proof.
  pose proof (common_side_law _ _ _ _ role) as sg.
  destruct (edge_law _ _ _ _ role) as [t [many second]].
  pose proof (first_slope _ _ _ (proj1 role) (proj1 (proj2 (proj2 (proj2 role))))) as sq.
  pose (x:=Xdiff c a). pose (y:=Ydiff c a).
  pose (z:=Xdiff c b). pose (w:=Ydiff c b).
  change (0<x*z)%Z in sg.
  change ((0<x -> -149*x <= 640*y /\ 5*y <= -x) /\
    (x<0 -> -149*(-x) <= 640*(-y) /\ 5*(-y) <= -(-x)))%Z in sq.
  change (Side w (-z)%Z t \/ Side (-w)%Z z t) in second.
  change (0<x*z+y*w /\ 187389*Z.abs (x*w-y*z)<=339815*(x*z+y*w))%Z.
  destruct (Z_lt_ge_dec 0 x) as [hx|hx].
  - assert (hz : (0<z)%Z) by nia.
    exact (trade x y z w hx hz (proj1 sq hx) (second_slope z w t hz many second)).
  - assert (hz : (z<0)%Z) by nia. assert (h:(x<0)%Z) by nia.
    assert (alt: Side (-w)%Z (-(-z))%Z t \/ Side (-(-w))%Z (-z)%Z t).
    { rewrite !Z.opp_involutive. now destruct second; auto. }
    pose proof (trade (-x) (-y) (-z) (-w) ltac:(lia) ltac:(lia) (proj2 sq h)
      (second_slope (-z)%Z (-w)%Z t ltac:(lia) many alt)) as bound.
    now rewrite !Z.mul_opp_opp in bound.
Qed.

Theorem lower_law : LowerLaw.
Proof.
  intros d c a b h. destruct (order_law _ _ _ _ h) as [role|role].
  - exact (ordered _ _ _ _ role).
  - pose proof (ordered _ _ _ _ role) as r.
    assert (p: Product c b a = Product c a b) by (unfold Product,addZ,mulZ; nia).
    assert (q: Area c b a=(-Area c a b)%Z) by (unfold Area,mulZ,subZ;nia).
    unfold AtLeast,mag in r. now rewrite p,q,Z.abs_opp in r.
Qed.

Definition pivot : Spot := (81947685%Z,(-8409999)%Z).
Definition tipA : Spot := ((-49467355)%Z,22185065%Z).
Definition tipB : Spot := (23253055%Z,(-73642765)%Z).
Definition chosen : Field := quartet ++ [(239%Z,(-758)%Z);(363%Z,(-621)%Z);(635%Z,(-320)%Z)].

Theorem count_seven : hits report (inMask chosen) = 7.
Proof. vm_compute. reflexivity. Qed.

Theorem equality_at_corner : Equality pivot tipA tipB.
Proof. split. vm_compute. reflexivity. vm_compute. reflexivity. Qed.

Theorem reaches_seven : Seven (970*100+90) pivot tipA tipB.
Proof.
  exists (inMask chosen). split.
  - split. unfold positive. apply Nat.lt_0_succ.
    split. discriminate. split. discriminate.
    intros p hp. apply in_points in hp.
    destruct hp as [e|[e|[e|[e|[e|[e|[e|e]]]]]]]; try contradiction; subst p.
    + exists ((-49467355)%Z,(22185065)%Z). split.
      * vm_compute; split; discriminate.
      * left. unfold Segment,both. split. vm_compute. reflexivity.
        unfold inRange. vm_compute. intuition discriminate.
    + exists ((-24178395)%Z,(16297479)%Z). split.
      * vm_compute; split; discriminate.
      * left. unfold Segment,both. split. vm_compute. reflexivity.
        unfold inRange. vm_compute. intuition discriminate.
    + exists ((12670245)%Z,(7718655)%Z). split.
      * vm_compute; split; discriminate.
      * left. unfold Segment,both. split. vm_compute. reflexivity.
        unfold inRange. vm_compute. intuition discriminate.
    + exists ((60483365)%Z,(-3412837)%Z). split.
      * vm_compute; split; discriminate.
      * left. unfold Segment,both. split. vm_compute. reflexivity.
        unfold inRange. vm_compute. intuition discriminate.
    + exists ((23253055)%Z,(-73642765)%Z). split.
      * vm_compute; split; discriminate.
      * right. unfold Segment,both. split. vm_compute. reflexivity.
        unfold inRange. vm_compute. intuition discriminate.
    + exists ((35255525)%Z,(-60303311)%Z). split.
      * vm_compute; split; discriminate.
      * right. unfold Segment,both. split. vm_compute. reflexivity.
        unfold inRange. vm_compute. intuition discriminate.
    + exists ((61603605)%Z,(-31020255)%Z). split.
      * vm_compute; split; discriminate.
      * right. unfold Segment,both. split. vm_compute. reflexivity.
        unfold inRange. vm_compute. intuition discriminate.
  - unfold below,sevenN. rewrite count_seven. exact (Nat.le_refl _).
Qed.

Theorem sharp_law : SharpLaw.
Proof.
  exists (970*100+90),pivot,tipA,tipB. exact (conj reaches_seven equality_at_corner).
Qed.
