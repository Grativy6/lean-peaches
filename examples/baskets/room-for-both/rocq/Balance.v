From Stdlib Require Import Arith Bool Lia.
Require Import RunNames Printer Overlap.

Definition Rows := nat -> Profile.
Definition allRows (p : Rows -> Prop) := forall f, p f.
Definition someRows (p : Rows -> Prop) := exists f, p f.
Fixpoint spanOf (f : Rows) (m : nat) : Profile :=
  match m with 0 => empty | S k => fun i => spanOf f k i || f k i end.
Fixpoint weight (d : Profile) (n : nat) : nat :=
  match n with 0 => 0 | S k => weight d k + asN (d k) end.
Fixpoint compress (d f : Profile) (n : nat) : nat :=
  match n with
  | 0 => 0
  | S k => if d k then 2*compress d f k + asN (f k) else compress d f k
  end.
Definition shift (k : nat) (a : Profile) : Profile := fun i => a (i+k).
Fixpoint block (side : bool) (offst n : nat) (finish : Profile -> Plan) : Plan :=
  match n with
  | 0 => finish empty
  | S i => (if side then askA else askB) (fun x => x (i+offst))
      (fun v => block side offst i (fun z => finish (replaceAt z i v)))
  end.
Definition subN (x y : nat) := x-y.
Definition crop (n : nat) (a : Profile) : Profile := fun i => if Nat.ltb i n then a i else false.
Definition upper (k : nat) (a : Profile) : Profile := fun i => if Nat.ltb i k then false else a (i-k).
Definition ifPlan (b : bool) (x y : Plan) := if b then x else y.
Definition timesN (a b : nat) := a*b.
Definition eight := 8.
Definition nine := 9.

Definition Different : nat -> nat -> Rows -> Prop :=
fun n r f => allN (fun i => allN (fun j => implies (ltN i r) (implies (ltN j r)
  (implies (Target n (f i) (f j)) (eqN i j)))))
.

Definition SpaceFor : nat -> Plan -> nat -> nat -> nat -> Prop :=
fun n t q r s => someRows (fun f => someRows (fun g =>
  both (both (Different n r f) (Different n s g))
    (both (allN (fun i => implies (ltN i r)
        (someProfile (fun b => eqN (path t (f i) b) q))))
      (allN (fun j => implies (ltN j s)
        (someProfile (fun a => eqN (path t a (g j)) q)))))))
.

Definition Split : nat -> nat -> nat -> Prop :=
fun n r s => someN (fun k => both (leN k n)
  (both (leN r (power k)) (leN s (power (subN n k)))))
.

Definition CanKeep : nat -> nat -> nat -> Prop :=
fun n r s => somePlan (fun t => both (Correct n t)
  (both (leN (depth t) (successor n)) (SpaceFor n t (path t empty empty) r s)))
.

Definition SpanLaw : Prop :=
allN (fun n => allN (fun r => allRows (fun f => implies (Different n r f)
  (leN r (power (weight (spanOf f r) n))))))
.

Definition BoundLaw : Prop :=
allN (fun n => allPlan (fun t => allProfile (fun a => allProfile (fun b =>
  allN (fun r => allN (fun s => implies (Correct n t)
    (implies (eqB (outcome t a b) lit)
      (implies (SpaceFor n t (path t a b) r s) (Split n r s)))))))))
.

Definition Finish : nat -> nat -> Profile -> Plan :=
fun hi lo x => ifPlan (clear hi x full)
  (block off zero lo (fun z => askA (fun a => clear lo a z) (fun y => leaf y)))
  (block lit zero lo (fun z => askB
    (fun b => andB (clear hi x (shift lo b)) (clear lo z b)) (fun y => leaf y)))
.

Definition Exchange : nat -> nat -> Plan :=
fun hi lo => block lit lo hi (Finish hi lo)
.

Definition PlanLaw : Prop :=
allN (fun hi => allN (fun lo => both
  (eqN (depth (Exchange hi lo)) (successor (addN hi lo)))
  (Correct (addN hi lo) (Exchange hi lo))))
.

Definition EmptyPathLaw : Prop :=
allN (fun hi => allN (fun lo => allProfile (fun a => allProfile (fun b =>
  implies (Target hi (shift lo a) empty) (implies (Target lo b empty)
    (eqN (path (Exchange hi lo) a b) (power (addN hi lo))))))))
.

Definition AchieveLaw : Prop :=
allN (fun hi => allN (fun lo => SpaceFor (addN hi lo) (Exchange hi lo)
  (path (Exchange hi lo) empty empty) (power lo) (power hi)))
.

Definition ExactLaw : Prop :=
allN (fun n => allN (fun r => allN (fun s => iffP (CanKeep n r s) (Split n r s))))
.

Definition ProductTrapLaw : Prop :=
both (leN (timesN three five) (power four))
  (both (deny (CanKeep four three five)) (CanKeep five three five))
.

Definition DeskLaw : Prop :=
both (CanKeep seventeen (power eight) (power nine))
  (deny (CanKeep seventeen (successor (power eight)) (successor (power eight))))
.

Lemma occurs f r i : spanOf f r i=true <-> exists j, j<r /\ f j i=true.
Proof.
  induction r as [|r ih].
  - split; [discriminate|intros [j [h _]];lia].
  - cbn [spanOf]. rewrite orb_true_iff,ih. split.
    + intros [[j [e t]]|t].
      * exists j. split;[lia|assumption].
      * exists r. split;[lia|assumption].
    + intros [j [e t]]. destruct (Nat.eq_dec j r) as [hit|miss].
      * right. now subst.
      * left. exists j. split;[lia|assumption].
Qed.

Lemma tight d f n : compress d f n < 2^weight d n.
Proof.
  induction n as [|k ih].
  - exact (Nat.lt_0_succ 0).
  - cbn [compress weight]. destruct (d k).
    + change (2*compress d f k+asN (f k)<2^(weight d k+1)).
      rewrite Nat.add_1_r,Nat.pow_succ_r by lia. destruct (f k);cbn [asN];lia.
    + cbn [asN]. rewrite Nat.add_0_r. assumption.
Qed.

Lemma recover f r i j (a : i<r) (b : j<r) n
    (h : compress (spanOf f r) (f i) n=compress (spanOf f r) (f j) n) :
    Target n (f i) (f j).
Proof.
  induction n as [|k ih].
  - intros m bad. unfold ltN in bad. lia.
  - cbn [compress] in h.
    assert (one : compress (spanOf f r) (f i) k=compress (spanOf f r) (f j) k /\ f i k=f j k).
    { destruct (spanOf f r k) eqn:e.
      - destruct (split_bit _ _ _ _ h) as [g t]. auto.
      - split; [exact h|]. destruct (f i k) eqn:u.
        + rewrite (proj2 (occurs f r k) (ex_intro _ i (conj a u))) in e. discriminate.
        + destruct (f j k) eqn:v; [|reflexivity].
          rewrite (proj2 (occurs f r k) (ex_intro _ j (conj b v))) in e. discriminate. }
    destruct one as [p q]. intros m hm.
    destruct (Nat.eq_dec m k) as [e|ne];[subst;assumption|].
    apply (ih p m). unfold ltN in *. lia.
Qed.

Theorem span_law : SpanLaw.
Proof.
  intros n r f distinct.
  set (tag:=fun i => compress (spanOf f r) (f i) n).
  apply (proj1 (capacity_law _ _)). exists tag. split.
  - intros i _. exact (tight _ _ _).
  - apply (proj2 (label_law _ _)).
    intros i j hi hj e. exact (distinct i j hi hj (recover _ _ _ _ hi hj n e)).
Qed.

Lemma sum_bound n u v (h : forall i, i<n -> u i=true -> v i=false) :
    weight u n+weight v n<=n.
Proof.
  induction n as [|k ih]; [reflexivity|].
  assert (e : weight u k + weight v k<=k) by (apply ih;intros;apply h;auto;lia).
  specialize (h k ltac:(lia)). cbn [weight]. destruct (u k),(v k);
    cbn [asN];first [lia|specialize (h eq_refl);discriminate].
Qed.

Theorem bound_law : BoundLaw.
Proof.
  intros n t a b r s valid ok space.
  destruct space as [f [g [[fh gh] [lefts rights]]]].
  assert (dis : forall i, i<n -> spanOf f r i=true -> spanOf g s i=false).
  { intros k hk l. destruct (proj1 (occurs _ _ _) l) as [i [hi x]].
    destruct (lefts i hi) as [d h].
    destruct (spanOf g s k) eqn:e;[|reflexivity].
    destruct (proj1 (occurs _ _ _) e) as [j [hj y]].
    destruct (rights j hj) as [c e'].
    pose proof (eq_trans (proj2 (rectangle_law t _ _ _ _ e')) ok) as p.
    assert (w : PossibleA t (path t c (g j)) k).
    { exists (f i),d. split;[exact (eq_trans h (eq_sym e'))|exact x]. }
    pose proof (proj2 (cut_law n t valid _ _ p k hk) w) as bad.
    rewrite y in bad. discriminate. }
  pose proof (sum_bound _ _ _ dis) as w.
  exists (weight (spanOf f r) n). split;[unfold leN;lia|]. split.
  - exact (span_law _ _ _ fh).
  - apply Nat.le_trans with (power (weight (spanOf g s) n)).
    + exact (span_law _ _ _ gh).
    + unfold power,subN. apply Nat.pow_le_mono_r;lia.
Qed.

Lemma grow n x z (e : Target n z x) : Target (S n) (replaceAt z n (x n)) x.
Proof.
  intros i hi. unfold eqB,replaceAt. destruct (Nat.eq_dec i n).
  - now subst i.
  - apply e. unfold ltN in *. lia.
Qed.

Lemma dblock side k n m fin (h : forall z,depth (fin z)=m) :
  depth (block side k n fin)=n+m.
Proof.
  revert fin h. induction n as [|n ih];intros fin h.
  - exact (h empty).
  - destruct side; cbn [block depth]; rewrite !ih by (intro;apply h);lia.
Qed.

Lemma result_block (side : bool) k n fin a b out
    (h : forall z, Target n z (shift k (if side then a else b)) -> outcome (fin z) a b=out) :
    outcome (block side k n fin) a b=out.
Proof.
  revert fin h. induction n as [|n ih];intros fin h.
  - apply h. intros i hi. unfold ltN in hi. lia.
  - destruct side;cbn [block outcome]; apply ih; intros z e;apply h;
      exact (grow n _ z e).
Qed.

Lemma empty_block (side : bool) k n m fin a b
    (allOff : Target n (shift k (if side then a else b)) empty)
    (h : forall z, Target n z empty -> path (fin z) a b=m) :
    path (block side k n fin) a b=2^n*m.
Proof.
  revert fin allOff h. induction n as [|n ih];intros fin allOff h.
  - cbn [block]. rewrite Nat.pow_0_r,Nat.mul_1_l. apply h.
    intros i hi. unfold ltN in hi. lia.
  - assert (u : (if side then a else b) (n+k)=false) by exact (allOff n (Nat.lt_succ_diag_r n)).
    assert (e : Target n (shift k (if side then a else b)) empty).
    { intros i hi. apply allOff. unfold ltN in *. lia. }
    assert (w : forall z, Target n z empty -> path (fin (replaceAt z n false)) a b=m).
    { intros z t. apply h. exact (grow n empty z t). }
    specialize (ih (fun z => fin (replaceAt z n false)) e w).
    destruct side;cbn [block path]; rewrite u,ih,Nat.pow_succ_r by lia;cbn [asN];nia.
Qed.

Lemma compare_clear n x y a b (p : Target n x a) (q : Target n y b) :
  clear n x y = clear n a b.
Proof.
  induction n as [|n ih]; [reflexivity|].
  cbn [clear]. rewrite (p n (Nat.lt_succ_diag_r _)),(q n (Nat.lt_succ_diag_r _)).
  rewrite ih; try reflexivity;intros i h;first [apply p|apply q];unfold ltN in *;lia.
Qed.

Lemma same n x : Target n x x.
Proof. intros i hi. reflexivity. Qed.

Lemma vacuous n x (h : clear n x full=true) y : clear n x y=true.
Proof.
  apply (proj2 (check_law _ _ _)). intros i hi e.
  pose proof (proj1 (check_law _ _ _) h i hi e) as v. discriminate.
Qed.

Lemma chunks hi lo a b :
  clear (hi+lo) a b = (clear hi (shift lo a) (shift lo b) && clear lo a b).
Proof.
  induction hi as [|k ih].
  - reflexivity.
  - rewrite Nat.add_succ_l. cbn [clear]. rewrite ih. unfold shift.
    now rewrite <- !andb_assoc, (andb_comm (clear lo a b)).
Qed.

Lemma empty_clear n x : clear n x empty=true.
Proof. apply (proj2 (check_law _ _ _)). intros i hi e; reflexivity. Qed.

Lemma clear_left n x : clear n empty x=true.
Proof. apply (proj2 (check_law _ _ _)). intros i hi e;discriminate. Qed.

Lemma zero_shift n z a (h : Target n z (shift 0 a)) : Target n z a.
Proof.
  intros i hi. specialize (h i hi). unfold shift in h. now rewrite Nat.add_0_r in h.
Qed.

Theorem plan_law : PlanLaw.
Proof.
  intros hi lo. split.
  - assert (d : forall z,depth (Finish hi lo z)=lo+1).
    { intro z. unfold Finish,ifPlan. destruct (clear hi z full);
        apply dblock;intro;reflexivity. }
    unfold eqN,Exchange,successor,addN. rewrite (dblock _ _ _ _ _ d). lia.
  - intros a b. unfold eqB,Exchange,addN. apply result_block. intros x hx.
    assert (t : clear hi x (shift lo b)=clear hi (shift lo a) (shift lo b))
      by exact (compare_clear _ _ _ _ _ hx (same _ _)).
    rewrite chunks,<-t. unfold Finish,ifPlan. destruct (clear hi x full) eqn:e.
    + rewrite (vacuous _ _ e). apply result_block. intros y hy.
      exact (compare_clear _ _ _ _ _ (same _ a) (zero_shift lo y b hy)).
    + apply result_block. intros z hz. cbn [outcome]. unfold andB.
      rewrite (compare_clear lo z b a b (zero_shift lo z a hz) (same _ _)). reflexivity.
Qed.

Theorem empty_path_law : EmptyPathLaw.
Proof.
  intros hi lo a b left right. unfold eqN,power,addN,Exchange.
  rewrite Nat.pow_add_r. apply empty_block;[exact left|]. intros z hz.
  assert (good : clear hi z full=true)
    by exact (eq_trans (compare_clear hi z full empty full hz (same _ _)) (clear_left _ _)).
  unfold Finish,ifPlan. rewrite good. rewrite <- (Nat.mul_1_r (2^lo)).
  apply empty_block.
  - intros i hi'. unfold shift,zero. rewrite Nat.add_0_r. exact (right _ hi').
  - intros y hy.
    assert (ok : clear lo a y=true)
      by exact (eq_trans (compare_clear lo _ _ _ _ (same _ a) hy) (empty_clear _ _)).
    cbn [path]. rewrite ok. reflexivity.
Qed.

Lemma index_unique m i j (hi : i < power m) (hj : j < power m)
    (e : Target m (digit i) (digit j)) : i=j.
Proof.
  exact (eq_trans (eq_sym (number_law m i hi))
      (eq_trans (pack_agree m (digit i) (digit j) e) (number_law _ _ hj))).
Qed.

Theorem achieve_law : AchieveLaw.
Proof.
  intros hi lo.
  set (x:=fun i => crop lo (digit i)).
  set (y:=fun i => upper lo (digit i)).
  pose proof (empty_path_law hi lo empty empty (fun _ _ => eq_refl) (same _ _)) as h0.
  exists x,y. split;split.
  - intros i j a b t. apply (index_unique lo i j a b).
    intros k hk. specialize (t k ltac:(unfold ltN,addN in *;lia)).
    unfold x,crop in t. rewrite (proj2 (Nat.ltb_lt _ _) hk) in t. exact t.
  - intros i j a b t. apply (index_unique hi i j a b).
    intros k hk. specialize (t (k+lo) ltac:(unfold ltN,addN in *;lia)).
    unfold y,upper in t.
    rewrite (proj2 (Nat.ltb_ge (k+lo) lo) ltac:(lia)), Nat.add_sub in t. exact t.
  - intros i _. exists empty. rewrite h0. apply empty_path_law;[|apply same].
    intros k _. unfold shift,x,crop. rewrite (proj2 (Nat.ltb_ge (k+lo) lo) ltac:(lia)). reflexivity.
  - intros i _. exists empty. rewrite h0. apply empty_path_law.
    + intros k hk. reflexivity.
    + intros k hk. unfold y,upper. rewrite (proj2 (Nat.ltb_lt _ _) hk). reflexivity.
Qed.

Lemma reduce n t q r s u v (h : SpaceFor n t q r s) (a : u<=r) (b : v<=s) :
  SpaceFor n t q u v.
Proof.
  destruct h as [f [g [[p w] [l d]]]]. exists f,g. split; split.
  - intros i j hi hj. apply p; unfold ltN in *;lia.
  - intros i j hi hj. apply w; unfold ltN in *;lia.
  - intros i hi. apply l. unfold ltN in *;lia.
  - intros j hj. apply d. unfold ltN in *;lia.
Qed.

Theorem exact_law : ExactLaw.
Proof.
  intros n r s. split.
  - intros [t [valid [_ ready]]].
    exact (bound_law n t empty empty r s valid
        (eq_trans (valid _ _) (empty_clear _ _)) ready).
  - intros [k [hk [p q]]]. destruct (plan_law (n-k) k) as [a b].
    assert (e : addN (n-k) k=n) by (unfold addN,leN in *;lia).
    pose proof (achieve_law (n-k) k) as c.
    cbv beta in c. rewrite e in a,b,c. exists (Exchange (n-k) k).
    split;[assumption|]. split; [rewrite a;reflexivity|].
    exact (reduce _ _ _ _ _ _ _ c p q).
Qed.

Lemma narrow n k m (h : n<=k) (b : leN m (power n)) : m<=2^k.
Proof. exact (Nat.le_trans _ _ _ b (Nat.pow_le_mono_r 2 n k ltac:(lia) h)). Qed.

Theorem product_trap_law : ProductTrapLaw.
Proof.
  split.
  - change (15<=16). lia.
  - split.
    + intro h. destruct (proj1 (exact_law _ _ _) h) as [k [e [a b]]].
      destruct (Nat.le_gt_cases k 1) as [u|u].
      * pose proof (narrow _ _ _ u a) as bad. change (3<=2) in bad. lia.
      * pose proof (narrow (subN four k) 2 five ltac:(unfold subN,four;lia) b) as bad.
        change (5<=4) in bad. lia.
    + apply (proj2 (exact_law _ _ _)). exists 2. unfold both,leN,power,subN,three,five. cbn. lia.
Qed.

Theorem desk_law : DeskLaw.
Proof.
  split.
  - apply (proj2 (exact_law _ _ _)). exists 8. split;[change (8<=17);lia|].
    split;reflexivity.
  - intro h. destruct (proj1 (exact_law _ _ _) h) as [k [_ [a b]]].
    destruct (Nat.le_gt_cases k 8) as [u|u].
    + pose proof (narrow _ _ _ u a) as bad. change (S (2^8)<=2^8) in bad. lia.
    + pose proof (narrow (subN seventeen k) 8 _ ltac:(unfold subN,seventeen;lia) b) as bad.
      change (S (2^8)<=2^8) in bad. lia.
Qed.
