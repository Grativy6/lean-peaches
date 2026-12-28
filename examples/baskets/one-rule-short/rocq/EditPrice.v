From Stdlib Require Import Arith Bool Lia.
Require Import RunNames LineItems EveryQuote DecisionTime AllPairs BeforeGroups OmissionClock RuleBook SameScore Overcount.

Definition Miss : nat -> nat -> Menu -> Mark -> bool :=
fun n m d u => notB (Accepts n m d (Opposite u))
.

Definition Full : nat -> nat -> Menu -> Mark -> Prop :=
fun n m d u => eachMark (fun a =>
   implies (Minimal n m d a) (deny (EveryQuote.Sub m a u)))
.

Definition Omitted : nat -> nat -> Menu -> Mark -> Mark -> Prop :=
fun n m d s u => eachMark (fun a => implies (Minimal n m d a)
    (implies (EveryQuote.Sub m a u) (EqualOn m a s)))
.

Definition Shortened : nat -> nat -> Menu -> Mark -> nat -> Mark -> Prop :=
fun n m d s x u => both (Omitted n m d s u)
    (deny (EveryQuote.Sub m (Erase s x) u))
.

Definition ValidEdit : nat -> nat -> Menu -> Mark -> nat -> bool -> Prop :=
fun n m d s x b => both (Minimal n m d s)
    (implies (eqB b lit) (both (ltN x m) (eqB (s x) lit)))
.

Definition Base : Mark -> nat -> bool -> Mark :=
fun s x b i => bitIf b (Erase s x i) (s i)
.

Definition Enlarge : Mark -> nat -> Mark :=
fun s j i => orB (sameN i j) (s i)
.

Definition Needed : nat -> nat -> Menu -> Mark -> Mark -> Prop :=
fun n m d s u => allN (fun j => implies (ltN j m)
   (implies (eqB (s j) lit) (deny (Meets n m d (Erase u j)))))
.

Definition Clear : nat -> nat -> Menu -> Mark -> bool -> Mark -> bool :=
fun n m d s b u => bitIf b (notB (Miss n m d u))
   (notB (anyIndex m (fun j => andB (s j) (Miss n m d (Erase u j)))))
.

Definition Flips : nat -> nat -> Menu -> Mark -> nat -> bool -> Mark -> bool :=
fun n m d s x b u => andB (FitsInside m (Base s x b) u) (Clear n m d s b u)
.

Definition Payment : nat -> nat -> Menu -> Mark -> nat -> bool -> Pay :=
fun n m d s x b e => PayIf (Flips n m d s x b (Opposite e))
.

Definition Cost : nat -> nat -> Menu -> Mark -> nat -> bool -> nat :=
fun n m d s x b => Weighted m (Payment n m d s x b)
.

Definition NoExtra : nat -> nat -> Menu -> Mark -> nat -> bool -> Prop :=
fun n m d s x b => allN (fun j => implies (ltN j m)
   (implies (eqB (Base s x b j) off)
     (eqB (Flips n m d s x b (Enlarge (Base s x b) j)) off)))
.

Definition CE : Mark :=
fun i => orB (sameN i two) (sameN i four)
.

Definition DE : Mark :=
fun i => orB (sameN i three) (sameN i four)
.

Definition BD : Mark :=
fun i => orB (sameN i one) (sameN i three)
.

Definition Dozen : nat :=
times two six
.

Definition Critical : nat -> nat -> Menu -> Mark -> Mark :=
fun n m d u j => andB (u j) (notB (Miss n m d (Erase u j)))
.

Definition MissLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => eachMark (fun u =>
  iffP (eqB (Miss n m d u) lit) (Meets n m d u)))))
.

Definition SmallLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => eachMark (fun u =>
  implies (Meets n m d u)
    (someRead (fun a => both (Minimal n m d a) (EveryQuote.Sub m a u)))))))
.

Definition FullLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => eachMark (fun u =>
  iffP (Full n m d u) (deny (Meets n m d u))))))
.

Definition ReviewLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => allMap (fun r =>
  implies (Order (successor m) r)
    (iffP (Survives t k m d r) (Full (Ways t k) m (Rivals t k d) (Opposite (Early r)))))))))
.

Definition OnlyLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => eachMark (fun s => eachMark (fun u =>
  implies (Minimal n m d s)
    (iffP (both (deny (Full n m d u)) (Omitted n m d s u))
       (both (EveryQuote.Sub m s u) (Needed n m d s u))))))))
.

Definition DropLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => eachMark (fun s => eachMark (fun u =>
  implies (Minimal n m d s)
    (iffP (eqB (Flips n m d s zero off u) lit)
      (both (deny (Full n m d u)) (Omitted n m d s u))))))))
.

Definition TrimLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => eachMark (fun s => allN (fun x => eachMark (fun u =>
  iffP (eqB (Flips n m d s x lit u) lit)
    (both (Full n m d u) (deny (Shortened n m d s x u)))))))))
.

Definition TurnLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => eachMark (fun s => allN (fun x => eachMark (fun u =>
  both (implies (Full n m d u) (Omitted n m d s u))
    (implies (Shortened n m d s x u) (Full n m d u))))))))
.

Definition ShiftLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => eachMark (fun s => allN (fun x => eachMark (fun u =>
  implies (ValidEdit n m d s x lit)
    (implies (eqB (Flips n m d s zero off u) lit)
       (eqB (Flips n m d s x lit (Erase u x)) lit))))))))
.

Definition IntervalLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => eachMark (fun s => allN (fun x => allB (fun b => eachMark (fun u => eachMark (fun h =>
  implies (EveryQuote.Sub m (Base s x b) h)
    (implies (EveryQuote.Sub m h u) (implies (eqB (Flips n m d s x b u) lit)
       (eqB (Flips n m d s x b h) lit)))))))))))
.

Definition BaseLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => eachMark (fun s => allN (fun x => allB (fun b =>
  implies (ValidEdit n m d s x b)
   (eqB (Flips n m d s x b (Base s x b)) lit)))))))
.

Definition PriceLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => eachMark (fun s => allN (fun x => allB (fun b =>
  eqN (Tally m (Payment n m d s x b)) (Cost n m d s x b)))))))
.

Definition PointLaw : Prop :=
allN (fun m => eachPay (fun f => eachMark (fun s =>
  implies (Scope m f)
    (both (leN (f s) (splitPay m f))
      (iffP (eqN (splitPay m f) (f s))
        (eachMark (fun u => implies (ltN zero (f u)) (EqualOn m u s))))))))
.

Definition FloorLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => eachMark (fun s => allN (fun x => allB (fun b =>
  implies (ValidEdit n m d s x b)
    (leN (Weight m (Base s x b)) (Cost n m d s x b))))))))
.

Definition NeighborsLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => eachMark (fun s => allN (fun x => allB (fun b =>
  implies (ValidEdit n m d s x b)
    (iffP (eqN (Cost n m d s x b) (Weight m (Base s x b)))
      (NoExtra n m d s x b))))))))
.

Definition PositiveLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => eachMark (fun s => allN (fun x => allB (fun b =>
  implies (ValidEdit n m d s x b) (ltN zero (Cost n m d s x b))))))))
.

Definition PartitionLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => eachMark (fun s =>
  implies (Minimal n m d s) (implies (NoSharing n m d)
    (implies (allN (fun j => implies (ltN j m)
       (someN (fun i => both (ltN i n) (eqB (d i j) lit)))))
      (eqN (Cost n m d s zero off) (Weight m s))))))))
.

Definition BlueLaw : Prop :=
both (eqN (Cost four five Blue BD zero off) (times three Dozen))
    (both (eqN (Cost four five Blue CE zero off) (times five Dozen))
       (eqN (Cost four five Blue DE zero off) (times two Dozen)))
.

Definition GoldLaw : Prop :=
both (eqN (Cost four five Gold CE zero off) (times two Dozen))
    (both (eqN (Cost four five Blue CE four lit) (times six Dozen))
      (eqN (Cost four five Gold CE four lit) (times (successor six) Dozen)))
.

Definition CriticalLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => eachMark (fun s => eachMark (fun u =>
  implies (Minimal n m d s)
    (iffP (eqB (Flips n m d s zero off u) lit)
     (EqualOn m (Critical n m d u) s)))))))
.

Definition CoreLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => eachMark (fun u =>
  iffP (Meets n m d (Critical n m d u))
   (Minimal n m d (Critical n m d u))))))
.

Theorem miss_law : MissLaw.
Proof.
  intros n m d u. unfold iffP,eqB,Miss,notB,lit.
  rewrite Bool.negb_true_iff. split.
  - intros no i l. destruct (anyIndex m (fun j => d i j && u j)) eqn:q.
    + rewrite DecisionTime.any_ok in q. destruct q as [j [hj h]].
      exists j. split;[exact hj|exact (proj1 (Bool.andb_true_iff _ _) h)].
    + rewrite DecisionTime.not_exists in q.
      assert (a:Accepts n m d (Opposite u)=true).
      { apply (proj2 (witness_law _ _ _ _)). exists i. split;[exact l|].
        intros j hj on. specialize (q j hj). rewrite on in q. apply Bool.negb_true_iff. exact q. }
      congruence.
  - intro hits. destruct (Accepts n m d (Opposite u)) eqn:e;[|reflexivity].
    destruct (proj1 (witness_law _ _ _ _) e) as [i [l sub]].
    destruct (hits i l) as [j [hj [on y]]].
    specialize (sub j hj on). unfold eqB,lit,Opposite,notB in sub. rewrite y in sub. discriminate.
Qed.

Theorem small_law : SmallLaw.
Proof.
  intros n m d.
  enough (aux:forall k u,size m u<=k -> Meets n m d u ->
      exists a,Minimal n m d a /\ Sub m a u).
  { intros u h. exact (aux (size m u) _ (Nat.le_refl _) h). }
  intro k. induction k as [k ih] using lt_wf_ind. intros u le hit.
  destruct (anyIndex m (fun j => u j && Miss n m d (Erase u j))) eqn:e.
  - apply DecisionTime.any_ok in e. destruct e as [j [l y]].
    apply Bool.andb_true_iff in y. destruct y as [on h].
    pose proof (BeforeGroups.erase_size _ _ _ l on) as shorter.
    destruct (ih _ (Nat.lt_le_trans _ _ _ shorter le) _ (Nat.le_refl _) (proj1 (miss_law _ _ _ _) h))
      as [a [v sub]].
    exists a. split;[exact v|]. intros i hi yes. exact (proj1 (proj1 (erase_on _ _ _) (sub i hi yes))).
  - rewrite DecisionTime.not_exists in e. exists u. split;[|intros i hi y;exact y].
    apply Overcount.delete_law. split;[exact hit|].
    intros j l on h. specialize (e j l). rewrite on,(proj2 (miss_law _ _ _ _) h) in e. discriminate.
Qed.

Theorem full_law : FullLaw.
Proof.
  intros n m d u. split.
  - intros passes hit. destruct (small_law _ _ _ _ hit) as [a [small sub]]. exact (passes _ small sub).
  - intros no a small sub. exact (no (Overcount.monotone _ _ _ _ _ sub (proj1 small))).
Qed.

Theorem review_law : ReviewLaw.
Proof.
  intros t k m d r ord.
  refine (iff_trans (SameScore.decision_law _ _ _ _ _ ord)
    (iff_trans _ (iff_sym (full_law _ _ _ _)))).
  pose proof (miss_law (Ways t k) m (Rivals t k d) (Opposite (Early r))) as h.
  unfold deny,eqB,lit,iffP,Miss,notB in *.
  rewrite <- h.
  assert (eq:Accepts (Ways t k) m (Rivals t k d) (Opposite (Opposite (Early r)))=
       Accepts (Ways t k) m (Rivals t k d) (Early r)).
  { apply SameScore.local_read. intros j l. apply Bool.negb_involutive. }
  rewrite eq. destruct (Accepts (Ways t k) m (Rivals t k d) (Early r));cbn;intuition congruence.
Qed.

Lemma equal_hits m s u (eq:EqualOn m s u) : Sub m s u.
Proof. intros j l y. exact (eq_trans (eq_sym (eq j l)) y). Qed.

Lemma same_flip m s u (eq:EqualOn m s u) : EqualOn m u s.
Proof. intros j l. exact (eq_sym (eq j l)). Qed.

Lemma include_erased m a u x (part:Sub m a u) (gone:a x=false) : Sub m a (Erase u x).
Proof.
  intros i l y. apply erase_on. split;[exact (part i l y)|]. intro e. subst i.
  exact (Bool.diff_false_true (eq_trans (eq_sym gone) y)).
Qed.

Theorem only_law : OnlyLaw.
Proof.
  intros n m d s u small. split.
  - intros [no other].
    assert (hit:Meets n m d u).
    { destruct (Miss n m d u) eqn:e;[exact (proj1 (miss_law _ _ _ _) e)|].
      exfalso. apply no. apply (proj2 (full_law _ _ _ _)). intro h.
      pose proof (proj2 (miss_law _ _ _ _) h) as q. unfold eqB,lit in q. congruence. }
    destruct (small_law _ _ _ _ hit) as [a [ma sub]].
    pose proof (other _ ma sub) as eq. split.
    + intros j l y. exact (sub _ l (eq_trans (eq _ l) y)).
    + intros j l y again. destruct (small_law _ _ _ _ again) as [v [mv part]].
      pose proof (other v mv (fun h lh on => proj1 (proj1 (erase_on _ _ _) (part h lh on)))) as link.
      exact (proj2 (proj1 (erase_on _ _ _) (part j l (eq_trans (link _ l) y))) eq_refl).
  - intros [sub need]. split;[intro pass;exact (pass s small sub)|].
    intros a ma above. apply same_flip. apply (proj2 ma _ (proj1 small)).
    intros j l y. destruct (a j) eqn:e;[reflexivity|].
    exfalso. exact (need j l y (Overcount.monotone _ _ _ _ _ (include_erased _ _ _ _ above e) (proj1 ma))).
Qed.

Lemma cut_test n m d s u : Clear n m d s false u=true <-> Needed n m d s u.
Proof.
  unfold Clear,bitIf. cbn [negb]. change
   (negb (anyIndex m (fun j => s j && Miss n m d (Erase u j)))=true <-> Needed n m d s u).
  rewrite Bool.negb_true_iff,DecisionTime.not_exists. split.
  - intros no j l y h. specialize (no j l). rewrite y,(proj2 (miss_law _ _ _ _) h) in no. discriminate.
  - intros needed j l. destruct (s j) eqn:on;[|reflexivity].
    destruct (Miss n m d (Erase u j)) eqn:e;[|reflexivity].
    exfalso. exact (needed _ l on (proj1 (miss_law _ _ _ _) e)).
Qed.

Lemma keep_test n m d s u : Clear n m d s true u=true <-> ~Meets n m d u.
Proof.
  change (negb (Miss n m d u)=true <-> ~Meets n m d u).
  rewrite Bool.negb_true_iff. split.
  - intros e h. exact (Bool.diff_false_true (eq_trans (eq_sym e) (proj2 (miss_law _ _ _ _) h))).
  - intro no. destruct (Miss n m d u) eqn:e;[exfalso;apply no;apply miss_law;exact e|reflexivity].
Qed.

Lemma flip_test n m d s x b u :
    Flips n m d s x b u=true <-> Sub m (Base s x b) u /\ Clear n m d s b u=true.
Proof. unfold Flips,andB. rewrite Bool.andb_true_iff. split;intros [a c];split;try assumption;apply inside_law;exact a. Qed.

Theorem drop_law : DropLaw.
Proof.
  intros n m d s u small.
  refine (iff_trans (flip_test _ _ _ _ _ _ _) (iff_trans _ (iff_sym (only_law _ _ _ _ _ small)))).
  split;intros [h v];split;try exact h;apply cut_test;exact v.
Qed.

Theorem turn_law : TurnLaw.
Proof.
  intros n m d s x u. split.
  - intros full a small sub. exfalso. exact (full _ small sub).
  - intros [others missing] a small sub. pose proof (others _ small sub) as eq.
    apply missing. intros j l on. exact (sub j l (eq_trans (eq _ l) (proj1 (proj1 (erase_on _ _ _) on)))).
Qed.

Theorem trim_law : TrimLaw.
Proof.
  intros n m d s x u. split.
  - intro yes. destruct (proj1 (flip_test _ _ _ _ _ _ _) yes) as [sub ok].
    split;[exact (proj2 (full_law _ _ _ _) (proj1 (keep_test _ _ _ _ _) ok))|].
    intros [_ short]. exact (short sub).
  - intros [pass short]. apply (proj2 (flip_test _ _ _ _ _ _ _)).
    split;[|exact (proj2 (keep_test _ _ _ _ _) (proj1 (full_law _ _ _ _) pass))].
    destruct (FitsInside m (Erase s x) u) eqn:e.
    + exact (proj1 (inside_law _ _ _) e).
    + exfalso. apply short. split;[exact (proj1 (turn_law n m d s x u) pass)|].
      intro h. exact (Bool.diff_false_true (eq_trans (eq_sym e) (proj2 (inside_law _ _ _) h))).
Qed.

Lemma lift_erase m x h u (sub:Sub m h u) : Sub m (Erase h x) (Erase u x).
Proof.
  intros j l on. destruct (proj1 (erase_on _ _ _) on) as [a b].
  apply erase_on. split;[exact (sub _ l a)|exact b].
Qed.

Theorem shift_law : ShiftLaw.
Proof.
  intros n m d s x u valid yes.
  destruct (proj1 (flip_test _ _ _ _ _ _ _) yes) as [sub need].
  destruct (proj2 valid eq_refl) as [l y]. apply (proj2 (flip_test _ _ _ _ _ _ _)).
  split;[exact (lift_erase m x s u sub)|].
  exact (proj2 (keep_test _ _ _ _ _) (proj1 (cut_test _ _ _ _ _) need x l y)).
Qed.

Theorem interval_law : IntervalLaw.
Proof.
  intros n m d s x b u h base sub yes. apply (proj2 (flip_test _ _ _ _ _ _ _)).
  pose proof (proj2 (proj1 (flip_test _ _ _ _ _ _ _) yes)) as ok. split;[exact base|].
  destruct b.
  - apply keep_test. intro v. exact (proj1 (keep_test _ _ _ _ _) ok (Overcount.monotone _ _ _ _ _ sub v)).
  - pose proof (proj1 (cut_test _ _ _ _ _) ok) as need.
    apply cut_test. intros j l y v. exact (need j l y (Overcount.monotone _ _ _ _ _ (lift_erase _ _ _ _ sub) v)).
Qed.

Theorem base_law : BaseLaw.
Proof.
  intros n m d s x b valid. pose proof (proj2 (proj1 (Overcount.delete_law _ _ _ _) (proj1 valid))) as no.
  apply (proj2 (flip_test _ _ _ _ _ _ _)). split;[intros i l y;exact y|].
  destruct b.
  - destruct (proj2 valid eq_refl) as [l a]. exact (proj2 (keep_test _ _ _ _ _) (no x l a)).
  - exact (proj2 (cut_test _ _ _ _ _) no).
Qed.

Lemma transfer n m d s x b u h (e:EqualOn m u h)
    (y:Flips n m d s x b u=true) : Flips n m d s x b h=true.
Proof.
  pose proof (proj1 (proj1 (flip_test _ _ _ _ _ _ _) y)) as req.
  exact (interval_law n m d s x b u h
    (fun j l on => equal_hits _ _ _ e j l (req _ l on))
     (equal_hits _ _ _ (same_flip _ _ _ e)) y).
Qed.

Lemma varies n m d s x b u h (e:EqualOn m u h) :
    Flips n m d s x b u=Flips n m d s x b h.
Proof.
  assert (w:Flips n m d s x b u=true <-> Flips n m d s x b h=true).
  { split;apply transfer;[exact e|apply same_flip;exact e]. }
  destruct (Flips n m d s x b u),(Flips n m d s x b h);intuition congruence.
Qed.

Lemma op_m m u v (e:EqualOn m u v) : EqualOn m (Opposite u) (Opposite v).
Proof. intros i l. exact (f_equal notB (e i l)). Qed.

Lemma pay_scope n m d s x b : Scope m (Payment n m d s x b).
Proof.
  intros u v e. exact (f_equal PayIf (varies n m d s x b _ _ (op_m m u v e))).
Qed.

Theorem price_law : PriceLaw.
Proof. intros n m d s x b. exact (weight_law _ _ (pay_scope n m d s x b)). Qed.

Definition mark (s:Mark) m b : Mark := fun j => if Nat.eq_dec j m then b else s j.
Definition pairSum m (f:Pay) : Pay := fun s => f (mark s m false)+f (mark s m true).

Lemma mark_eq m s u b (e:EqualOn m s u) :
    EqualOn (S m) (mark s m b) (mark u m b).
Proof.
  intros j h. unfold mark. destruct (Nat.eq_dec j m) as [eq|ne];[reflexivity|].
  apply e. unfold ltN in *. lia.
Qed.

Lemma pair_scope m f (localF:Scope (S m) f) : Scope m (pairSum m f).
Proof.
  intros s u e. unfold pairSum,eqN. rewrite (localF _ _ (mark_eq m s u false e)),
     (localF _ _ (mark_eq m s u true e)). reflexivity.
Qed.

Lemma marked (s:Mark) m : EqualOn (S m) (mark s m (s m)) s.
Proof. intros j l. unfold mark. destruct (Nat.eq_dec j m) as [e|ne];[now subst j|reflexivity]. Qed.

Lemma pair_eq s m f (sc:Scope (S m) f) :
    pairSum m f s=f s+f (mark s m (negb (s m))).
Proof.
  pose proof (sc _ _ (marked s m)) as v. unfold eqN in v. unfold pairSum.
  destruct (s m);cbn [negb];rewrite v;lia.
Qed.

Lemma begin_eq m u s (e:EqualOn (S m) u s) : EqualOn m u s.
Proof. intros j l. apply e. unfold ltN in *. lia. Qed.

Theorem point_law : PointLaw.
Proof.
  intro m. induction m as [|m ih];intros f s sc.
  - assert (z:splitPay 0 f=f s).
    { apply sc. intros j l. inversion l. }
    split;[unfold leN;lia|]. split;[intros e u l j h;inversion h|intro;exact z].
  - pose proof (pair_scope m f sc) as localPair.
    assert (step:splitPay (S m) f=splitPay m (pairSum m f)) by reflexivity.
    destruct (ih (pairSum m f) s localPair) as [small sole].
    unfold leN in small. pose proof (pair_eq s m f sc) as z.
    assert (lo:f s<=pairSum m f s) by lia.
    split;[unfold leN;lia|]. split.
    + intros e u hu. unfold eqN in e. unfold ltN,zero in hu.
      assert (p:0<pairSum m f u) by (rewrite (pair_eq u m f sc);lia).
      assert (v:splitPay m (pairSum m f)=pairSum m f s) by lia.
      pose proof (proj1 sole v u p) as eq.
      assert (atM:u m=s m).
      { destruct (Bool.bool_dec (u m) (s m)) as [cmp|cmp];[assumption|].
        assert (ne:negb (s m)=u m) by (destruct (s m),(u m);trivial;congruence).
        pose proof (sc _ _ (mark_eq m s u (negb (s m)) (same_flip _ _ _ eq))) as b.
        rewrite ne,(sc _ _ (marked u m)) in b. unfold eqN in b. rewrite ne in z. lia. }
      intros j l. destruct (Nat.eq_dec j m) as [x|x];[subst j;exact atM|].
      apply eq. unfold ltN in *. lia.
    + intro single.
      assert (z0:f (mark s m (negb (s m)))=0).
      { destruct (Nat.eq_dec (f (mark s m (negb (s m)))) 0) as [e|ne];[assumption|].
        assert (h:0<f (mark s m (negb (s m)))) by lia.
        pose proof (single _ h m (Nat.lt_succ_diag_r _)) as bad. unfold eqB,mark in bad.
        destruct (Nat.eq_dec m m);[destruct (s m);discriminate|lia]. }
      assert (q:splitPay m (pairSum m f)=pairSum m f s).
      { apply (proj2 sole). intros u pos. unfold ltN,zero in pos. rewrite (pair_eq u m f sc) in pos.
        destruct (Nat.lt_ge_cases 0 (f u)) as [v|v].
        - exact (begin_eq _ _ _ (single u v)).
        - assert (a:0<f (mark u m (negb (u m)))) by lia.
          intros j l. pose proof (begin_eq _ _ _ (single _ a) j l) as y.
          unfold mark in y. destruct (Nat.eq_dec j m);[unfold ltN in l;lia|exact y]. }
      unfold eqN. lia.
Qed.

Definition expense n m d s x b : Pay := fun h => Weight m h * Payment n m d s x b h.

Lemma expense_scope n m d s x b : Scope m (expense n m d s x b).
Proof.
  intros h u eq. unfold expense,Weight,eqN.
  rewrite (SameScore.size_ext m h u eq),(pay_scope n m d s x b h u eq). reflexivity.
Qed.

Lemma weight_pos m u : 0<Weight m u.
Proof.
  apply Nat.mul_pos. split;exact (OmissionClock.positive_law zero _ Blank).
Qed.

Lemma weight_sym m u : Weight m (Opposite u)=Weight m u.
Proof.
  assert (h:forall l,size l (Opposite u)+size l u=l).
  { induction l as [|l ih];[reflexivity|].
    cbn [size]. unfold Opposite,notB in *.
    destruct (u l);cbn [negb];lia. }
  specialize (h m). unfold Weight,times,minus.
  replace (m-size m (Opposite u)) with (size m u) by lia.
  replace (m-size m u) with (size m (Opposite u)) by lia. apply Nat.mul_comm.
Qed.

Lemma opp m s : EqualOn m (Opposite (Opposite s)) s.
Proof. intros j l. apply Bool.negb_involutive. Qed.

Lemma charge n m d s x b u (y:Flips n m d s x b u=true) :
    expense n m d s x b (Opposite u)=Weight m u.
Proof.
  unfold expense,Payment,PayIf.
  rewrite (varies n m d s x b _ _ (opp m u)),y,weight_sym.
  unfold choose,one. apply Nat.mul_1_r.
Qed.

Lemma exposed n m d s x b e (y:0<expense n m d s x b e) :
    Flips n m d s x b (Opposite e)=true.
Proof.
  destruct (Flips n m d s x b (Opposite e)) eqn:q;[reflexivity|].
  unfold expense,Payment,PayIf in y. rewrite q in y. change (0<Weight m e*0) in y. lia.
Qed.

Lemma prices n m d s x b (edit:ValidEdit n m d s x b) :
    Weight m (Base s x b)<=Cost n m d s x b /\
    (Cost n m d s x b=Weight m (Base s x b) <->
      forall u,Flips n m d s x b u=true -> EqualOn m u (Base s x b)).
Proof.
  pose (a:=Base s x b).
  pose proof (charge n m d s x b a (base_law _ _ _ _ _ _ edit)) as count.
  destruct (point_law m _ (Opposite a) (expense_scope n m d s x b)) as [lo exactAt].
  split;[rewrite count in lo;exact lo|]. split.
  - intros e u on.
    assert (l:0<expense n m d s x b (Opposite u)).
    { rewrite (charge _ _ _ _ _ _ _ on). apply weight_pos. }
    pose proof (op_m _ _ _ (proj1 exactAt (eq_trans e (eq_sym count)) _ l)) as eq.
    intros j hj. exact (eq_trans (eq_sym (opp m u j hj)) (eq_trans (eq j hj) (opp m a j hj))).
  - intro all. refine (eq_trans (proj2 exactAt _) count).
    intros u l. pose proof (op_m _ _ _ (all _ (exposed _ _ _ _ _ _ _ l))) as eq.
    intros j hj. exact (eq_trans (eq_sym (opp m u j hj)) (eq j hj)).
Qed.

Theorem floor_law : FloorLaw.
Proof. intros n m d s x b valid. exact (proj1 (prices _ _ _ _ _ _ valid)). Qed.

Lemma larger u j i : Enlarge u j i=true <-> i=j \/ u i=true.
Proof. unfold Enlarge,orB,sameN. rewrite Bool.orb_true_iff,Nat.eqb_eq. reflexivity. Qed.

Theorem neighbors_law : NeighborsLaw.
Proof.
  intros n m d s x b valid. pose (a:=Base s x b). split.
  - intros equal j h no.
    change (Flips n m d s x b (Enlarge a j)=false).
    destruct (Flips n m d s x b (Enlarge a j)) eqn:y;[|reflexivity].
    pose proof (proj1 (proj2 (prices _ _ _ _ _ _ valid)) equal _ y j h) as e.
    pose proof (proj2 (larger a j j) (or_introl eq_refl)) as p.
    pose proof (eq_trans (eq_sym p) (eq_trans e no)). discriminate.
  - intro no. apply (proj2 (proj2 (prices _ _ _ _ _ _ valid))).
    intros u on. pose proof (proj1 (proj1 (flip_test _ _ _ _ _ _ _) on)) as sub.
    apply same;[|exact sub]. intros j l y. change (a j=true).
    destruct (a j) eqn:z;[reflexivity|].
    assert (low:Sub m a (Enlarge a j)).
    { intros i h p. apply larger. right. exact p. }
    assert (hi:Sub m (Enlarge a j) u).
    { intros i li w. destruct (proj1 (larger _ _ _) w) as [e|p];[subst i;exact y|exact (sub _ li p)]. }
    pose proof (interval_law n m d s x b u (Enlarge a j) low hi on) as more.
    exact (False_rect _ (Bool.diff_false_true (eq_trans (eq_sym (no j l z)) more))).
Qed.

Theorem positive_law : PositiveLaw.
Proof.
  intros n m d s x b valid.
  exact (Nat.lt_le_trans _ _ _ (weight_pos m _) (floor_law n m d s x b valid)).
Qed.

Theorem partition_law : PartitionLaw.
Proof.
  intros n m d s small apart covers.
  assert (valid:ValidEdit n m d s 0 false).
  { split;[assumption|intro e;discriminate]. }
  apply (proj2 (neighbors_law _ _ _ _ _ _ valid)).
  intros j l hole. change (s j=false) in hole.
  destruct (covers j l) as [a [ha hit]].
  destruct (proj1 small a ha) as [x [lx [belongs yes]]].
  assert (ne:x<>j).
  { intro e. subst x. unfold eqB,lit in yes. congruence. }
  change (Flips n m d s 0 false (Enlarge s j)=false).
  destruct (Flips n m d s 0 false (Enlarge s j)) eqn:e;[|reflexivity].
  pose proof (proj1 (cut_test _ _ _ _ _) (proj2 (proj1 (flip_test _ _ _ _ _ _ _) e))) as need.
  exfalso. apply (need x lx yes). intros b hb.
  destruct (proj1 small b hb) as [y [ly [py vy]]].
  destruct (Nat.eq_dec x y) as [eq|diff].
  - subst y. pose proof (apart a b x ha hb lx belongs py) as ab. unfold eqN in ab. subst b.
    exists j. split;[exact l|]. split;[exact hit|]. apply erase_on. split;[apply larger;left;reflexivity|assumption].
  - exists y. split;[exact ly|]. split;[exact py|]. apply erase_on. split;[apply larger;right;exact vy|assumption].
Qed.

Theorem blue_law : BlueLaw.
Proof. vm_compute. repeat split;reflexivity. Qed.

Theorem gold_law : GoldLaw.
Proof. vm_compute. repeat split;reflexivity. Qed.

Lemma crucial n m d u j : Critical n m d u j=true <-> u j=true /\ ~Meets n m d (Erase u j).
Proof.
  unfold Critical,andB. rewrite Bool.andb_true_iff. split;intros [a h];split;try assumption.
  - apply Bool.negb_true_iff in h. intro bad.
    exact (Bool.diff_false_true (eq_trans (eq_sym h) (proj2 (miss_law _ _ _ _) bad))).
  - apply Bool.negb_true_iff. destruct (Miss n m d (Erase u j)) eqn:e;[|reflexivity].
    exfalso. exact (h (proj1 (miss_law _ _ _ _) e)).
Qed.

Theorem critical_law : CriticalLaw.
Proof.
  intros n m d s u small. split.
  - intro y. destruct (proj1 (flip_test _ _ _ _ _ _ _) y) as [inc ok].
    pose proof (proj1 (cut_test _ _ _ _ _) ok) as need.
    apply same.
    + intros j l hit. pose proof (proj2 (proj1 (crucial _ _ _ _ _) hit)) as no.
      destruct (s j) eqn:e;[reflexivity|].
      exfalso. exact (no (Overcount.monotone _ _ _ _ _ (include_erased m s u j inc e) (proj1 small))).
    + intros j l on. apply crucial. split;[exact (inc j l on)|exact (need j l on)].
  - intro e. pose proof (equal_hits _ _ _ (same_flip _ _ _ e)) as info.
    apply (proj2 (flip_test _ _ _ _ _ _ _)). split.
    + intros j l on. exact (proj1 (proj1 (crucial _ _ _ _ _) (info j l on))).
    + apply cut_test. intros j l on. exact (proj2 (proj1 (crucial _ _ _ _ _) (info j l on))).
Qed.

Theorem core_law : CoreLaw.
Proof.
  intros n m d u. split.
  - intro hit. apply Overcount.delete_law. split;[exact hit|]. intros j _ on survive.
    assert (incl:Sub m (Critical n m d u) u).
    { intros i l yes. exact (proj1 (proj1 (crucial _ _ _ _ _) yes)). }
    exact (proj2 (proj1 (crucial _ _ _ _ _) on)
      (Overcount.monotone _ _ _ _ _ (lift_erase _ _ _ _ incl) survive)).
  - intros [hit _]. exact hit.
Qed.
