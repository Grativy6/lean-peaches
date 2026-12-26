From Stdlib Require Import Arith Bool Lia.
Require Import RunNames LineItems EveryQuote DecisionTime AllPairs.

Definition Focus : nat -> nat -> nat -> Menu -> Mark -> nat -> Prop :=
fun t k m d f i => both (FinalOnly t k m d f)
  (both (ltN i m) (eqB (f i) lit))
.

Definition Group : nat -> Mark -> Mark -> Prop :=
fun m f s => allN (fun j => implies (ltN j m)
  (implies (eqB (s j) lit) (eqB (f j) off)))
.

Definition Opposite : Mark -> Mark :=
fun s x => notB (s x)
.

Definition Live : Mark -> Mark -> Mark :=
fun f s => Still f (Opposite s)
.

Definition Erase : Mark -> nat -> Mark :=
fun s j x => andB (s x) (notB (sameN j x))
.

Definition Gate : nat -> nat -> nat -> Menu -> Mark -> nat -> Mark -> bool :=
fun t k m d f i s => Lock t k m d (Live f s) i
.

Definition EarlierOne : nat -> View -> nat -> Mark -> Prop :=
fun m r i s => someN (fun j =>
  both (ltN j m) (both (eqB (s j) lit) (ltN (r j) (r i))))
.

Definition Required : nat -> nat -> nat -> Menu -> Mark -> nat -> Mark -> Prop :=
fun t k m d f i s => allMap (fun r => implies (Order m r)
  (implies (Ends t k m d r f) (EarlierOne m r i s)))
.

Definition Touches : nat -> nat -> Menu -> Mark -> Mark -> Prop :=
fun t m d s a => someN (fun j =>
  both (ltN j m) (both (eqB (s j) lit) (Accept t d j a)))
.

Definition PrimeGroup : nat -> nat -> nat -> Menu -> Mark -> nat -> Mark -> Prop :=
fun t k m d f i s => both (Group m f s)
  (both (eqB (Gate t k m d f i s) off)
    (allN (fun j => implies (ltN j m) (implies (eqB (s j) lit)
      (eqB (Gate t k m d f i (Erase s j)) lit)))))
.

Definition Avoid : nat -> Mark -> nat -> Mark -> View :=
fun m f i s => Probe m f i (Opposite s)
.

Definition Checks : nat -> nat -> nat -> Menu -> Mark -> nat -> View -> Prop :=
fun t k m d f w r =>
  allN (fun i => implies (ltN i m) (implies (eqB (f i) lit)
    (eachMark (fun s => implies (Group m f s)
      (implies (leN (size m s) w) (implies (Required t k m d f i s)
        (EarlierOne m r i s)))))))
.

Definition ExactWidth : nat -> nat -> nat -> Menu -> Mark -> nat -> Prop :=
fun t k m d f w => allMap (fun r => implies (Order m r)
  (iffP (Ends t k m d r f) (Checks t k m d f w r)))
.

Definition Universal : nat -> nat -> nat -> Prop :=
fun t k w => allN (fun m => allMenu (fun d => eachMark (fun f =>
    implies (FinalOnly t k m d f) (ExactWidth t k m d f w))))
.

Definition Gallery : nat -> nat -> Menu :=
fun t k i x => andB (notB (sameN i zero)) (Specialists t k (minus i one) x)
.

Definition AllOthers : Mark :=
fun i => notB (sameN i zero)
.

Definition AvoidLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  allN (fun i => eachMark (fun s =>
  implies (Focus t k m d f i) (implies (Group m f s)
    (both (Order m (Avoid m f i s))
      (both (deny (EarlierOne m (Avoid m f i s) i s))
        (iffP (Ends t k m d (Avoid m f i s) f)
          (eqB (Gate t k m d f i s) lit))))))))))))
.

Definition GroupLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  allN (fun i => eachMark (fun s =>
  implies (Focus t k m d f i) (implies (Group m f s)
    (iffP (Required t k m d f i s) (eqB (Gate t k m d f i s) off))))))))))
.

Definition TouchLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  allN (fun i => eachMark (fun s =>
  implies (Focus t k m d f i) (implies (Group m f s)
    (iffP (Required t k m d f i s)
      (eachMark (fun a => implies (Alone t k m d f i a) (Touches t m d s a))))))))))))
.

Definition SubLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  allN (fun i => eachMark (fun s =>
  implies (Focus t k m d f i) (implies (Group m f s)
    (implies (Required t k m d f i s)
      (someRead (fun u => both (EveryQuote.Sub m u s) (PrimeGroup t k m d f i u))))))))))))
.

Definition PrivateLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  allN (fun i => eachMark (fun s => allN (fun j =>
  implies (Focus t k m d f i) (implies (PrimeGroup t k m d f i s)
    (implies (ltN j m) (implies (eqB (s j) lit)
       (someN (fun b => both (ltN b (Ways t k))
        (both (Accept t d j (Trim t k d i b))
          (allN (fun x => implies (ltN x m) (implies (eqB (s x) lit)
            (implies (Accept t d x (Trim t k d i b)) (eqN x j)))))))))))))))))))
.

Definition OneLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  allN (fun i => eachMark (fun s => allN (fun j => eachMark (fun u =>
  implies (Focus t k m d f i) (implies (PrimeGroup t k m d f i s)
   (implies (ltN j m) (implies (eqB (f j) lit) (implies (Group m f u)
    (implies (Required t k m d f j u)
      (implies (deny (EarlierOne m (Avoid m f i s) j u))
        (both (eqN j i) (allN (fun x => implies (ltN x m) (eqB (u x) (s x))))))))))))))))))))
.

Definition RemovalLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  allN (fun i => eachMark (fun s =>
  implies (Focus t k m d f i) (implies (PrimeGroup t k m d f i s)
   (deny (Ends t k m d (Avoid m f i s) f))))))))))
.

Definition CompleteLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  allMap (fun r =>
  implies (FinalOnly t k m d f) (implies (Order m r)
    (iffP (Ends t k m d r f)
     (allN (fun i => implies (ltN i m) (implies (eqB (f i) lit)
       (eachMark (fun s => implies (PrimeGroup t k m d f i s) (EarlierOne m r i s))))))))))))))
.

Definition DepthLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  allN (fun w =>
  implies (FinalOnly t k m d f)
    (iffP (ExactWidth t k m d f w)
     (allN (fun i => implies (ltN i m) (implies (eqB (f i) lit)
       (eachMark (fun s => implies (PrimeGroup t k m d f i s) (leN (size m s) w)))))))))))))
.

Definition LimitLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  allN (fun i => eachMark (fun s =>
  implies (Focus t k m d f i) (implies (PrimeGroup t k m d f i s)
    (leN (size m s) (Ways t k))))))))))
.

Definition GalleryLaw : Prop :=
allN (fun t => allN (fun k =>
  both (Focus t k (successor (Ways t k)) (Gallery t k) FirstOnly zero)
  (both (PrimeGroup t k (successor (Ways t k)) (Gallery t k) FirstOnly zero AllOthers)
    (eqN (size (successor (Ways t k)) AllOthers) (Ways t k)))))
.

Definition UniversalLaw : Prop :=
allN (fun t => allN (fun k => allN (fun w =>
  iffP (Universal t k w) (leN (Ways t k) w))))
.

Definition SeventeenLaw : Prop :=
both (eqN (Ways seventeen two) (times seventeen (power three)))
  (both (Universal seventeen two (times seventeen (power three)))
    (deny (Universal seventeen two (minus (times seventeen (power three)) one))))
.

Definition PairsLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  allMap (fun r =>
  implies (FinalOnly t k m d f)
    (iffP (Checks t k m d f one r) (PassesPairs t k m d f r))))))))
.

Definition BridgeLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  implies (FinalOnly t k m d f)
    (iffP (ExactWidth t k m d f one) (TrustPairs t k m d f)))))))
.

Lemma gone f s i : Live f s i=false <-> f i=false /\ s i=false.
Proof. unfold Live,Still,Opposite,orB,notB. rewrite Bool.negb_involutive,Bool.orb_false_iff. reflexivity. Qed.

Lemma differs m i j f s (y:Group m f s) (a:f i=true) (l:j<m) (b:s j=true) : i<>j.
Proof. intro e. subst j. specialize (y i l b). unfold eqB,off in y. congruence. Qed.

Theorem avoid_law : AvoidLaw.
Proof.
  intros t k m d f i s [ok [hi on]] g.
  split;[apply order_law|]. split.
  - intros [j [hj [member l]]].
    pose proof (differs _ _ _ _ _ g on hj member) as ne.
    pose proof (proj2 (proj1 (probe_law m f i (Opposite s) j hi hj ne) l)) as a.
    unfold eqB,lit in member,a. unfold Opposite,notB in a. rewrite member in a. discriminate.
  - pose proof (access_law t k m d f i (Opposite s) ok hi) as test.
    split;[intro x;exact (proj1 test x on)|intro v;apply (proj2 test);intro;exact v].
Qed.

Theorem group_law : GroupLaw.
Proof.
  intros t k m d f i s focus valid.
  destruct (avoid_law _ _ _ _ _ _ _ focus valid) as [ord [none route]].
  split.
  - intro must. unfold eqB,off. destruct (Gate t k m d f i s) eqn:a;[|reflexivity].
    exfalso. exact (none (must _ ord (proj2 route eq_refl))).
  - intros failed r legal out. destruct focus as [_ [hi on]].
    destruct (proj2 (proj1 (receipt_law _ _ _ _ _ _ legal) out) i hi on) as [a [[l [p only]] earlier]].
    destruct (replacement_law t k m d (Live f s) i a failed l p) as [j [hj [ne [live other]]]].
    pose proof (only j hj ne other) as no. unfold eqB,off in no.
    unfold eqB,Live,Still,Opposite,orB,notB,lit in live.
    rewrite no,Bool.negb_involutive in live. exists j. exact (conj hj (conj live (earlier _ hj ne other))).
Qed.

Theorem touch_law : TouchLaw.
Proof.
  intros t k m d f i s focus valid. split.
  - intros must a [l [p only]].
    pose proof (proj1 (group_law _ _ _ _ _ _ _ focus valid) must) as failed.
    destruct (replacement_law t k m d (Live f s) i a failed l p) as [j [hj [ne [live other]]]].
    pose proof (only j hj ne other) as no. unfold eqB,off in no.
    unfold eqB,Live,Still,Opposite,orB,notB,lit in live.
    rewrite no,Bool.negb_involutive in live. exists j. exact (conj hj (conj live other)).
  - intros meet r legal out. destruct focus as [_ [hi on]].
    destruct (proj2 (proj1 (receipt_law _ _ _ _ _ _ legal) out) i hi on) as [a [sole early]].
    destruct (meet a sole) as [j [hj [h p]]]. exists j. split;[exact hj|].
    exact (conj h (early j hj (differs _ _ _ _ _ valid on hj h) p)).
Qed.

Lemma erased m s f (g:Group m f s) j : Group m f (Erase s j).
Proof. intros i hi y. exact (g i hi (proj1 (proj1 (Bool.andb_true_iff _ _) y))). Qed.

Lemma erase_size m j s (l:j<m) (on:s j=true) : size m (Erase s j)<size m s.
Proof.
  apply (strict m j).
  - intros i hi y. exact (proj1 (proj1 (Bool.andb_true_iff _ _) y)).
  - assumption.
  - unfold Erase,sameN,andB. rewrite on,Nat.eqb_refl. reflexivity.
  - assumption.
Qed.

Theorem sub_law : SubLaw.
Proof.
  intros t k m d f i s focus valid req.
  enough (forall n a,size m a<=n -> Group m f a -> Required t k m d f i a ->
       exists u,Sub m u a /\ PrimeGroup t k m d f i u) as aux
    by exact (aux _ _ (Nat.le_refl _) valid req).
  intro n. induction n as [n ih] using lt_wf_ind. intros a l g y.
  destruct (anyIndex m (fun j => a j && negb (Gate t k m d f i (Erase a j)))) eqn:cut.
  - apply any_ok in cut. destruct cut as [j [hj test]]. apply Bool.andb_true_iff in test.
    destruct test as [has lose]. apply Bool.negb_true_iff in lose.
    pose proof (Nat.lt_le_trans _ _ _ (erase_size m j a hj has) l) as smaller.
    pose proof (erased _ _ _ g j) as gc.
    destruct (ih _ smaller _ (Nat.le_refl _) gc
      (proj2 (group_law _ _ _ _ _ _ _ focus gc) lose)) as [u [x c]].
    exists u. split;[|exact c]. intros p hp v. exact (proj1 (proj1 (Bool.andb_true_iff _ _) (x p hp v))).
  - rewrite not_exists in cut. exists a. split;[intros x hx z;exact z|].
    split;[exact g|]. split;[exact (proj1 (group_law _ _ _ _ _ _ _ focus g) y)|].
    intros j hj on. specialize (cut j hj). rewrite on in cut. apply Bool.negb_false_iff. exact cut.
Qed.

Lemma extension t k d i b (l:b<Ways t k) :
    size t (Trim t k d i b)<=k /\ Accept t d i (Trim t k d i b).
Proof.
  assert (sub:Sub t (Trim t k d i b) (card t k b)).
  { intros x hx h. exact (proj1 (proj1 (Bool.andb_true_iff _ _) h)). }
  split.
  - pose proof (monotone _ _ _ sub). pose proof (size_law _ _ _ l) as price.
    unfold eqN,least in price. lia.
  - intros x hx h. exact (proj2 (proj1 (Bool.andb_true_iff _ _) h)).
Qed.

Theorem private_law : PrivateLaw.
Proof.
  intros t k m d f i s j focus essential hj has.
  destruct (proj1 (lock_law _ _ _ _ _ _) (proj2 (proj2 essential) j hj has))
    as [a [lim [fits only]]].
  destruct (spread_law t k a lim) as [b [hb sub]].
  assert (into:Sub t a (Trim t k d i b)).
  { intros x hx h. apply Bool.andb_true_iff. exact (conj (sub _ hx h) (fits _ hx h)). }
  assert (exclusive:forall x,x<m -> s x=true -> Accept t d x (Trim t k d i b) -> x=j).
  { intros x hx hx' ok.
    pose proof (differs _ _ _ _ _ (proj1 essential) (proj2 (proj2 focus)) hx hx') as ne.
    assert (accept:Accept t d x a).
    { intros y hy marked. exact (ok y hy (into y hy marked)). }
    pose proof (proj2 (proj1 (gone _ _ _) (only x hx ne accept))) as e.
    unfold Erase,andB,notB,sameN in e. rewrite hx' in e.
    symmetry. apply Nat.eqb_eq,Bool.negb_false_iff. exact e. }
  destruct (extension t k d i b hb) as [bound u].
  destruct (replacement_law t k m d (Live f s) i _ (proj1 (proj2 essential)) bound u)
    as [x [hx [ne [live p]]]].
  assert (old:Accept t d x a) by (intros y hy on;exact (p y hy (into y hy on))).
  pose proof (proj1 (proj1 (gone _ _ _) (only x hx ne old))) as goneX.
  unfold eqB,Live,Still,Opposite,orB,notB,lit in live.
  rewrite goneX,Bool.negb_involutive in live.
  pose proof (exclusive x hx live p) as eq. subst x.
  exists b. exact (conj hb (conj p exclusive)).
Qed.

Theorem one_law : OneLaw.
Proof.
  intros t k m d f i s j u focus essential hj keep valid need miss.
  destruct focus as [ok [hi on]].
  assert (eq:i=j).
  { destruct (Nat.eq_dec i j) as [x|x];[exact x|].
    destruct (proj1 (reach_law _ _ _ _ _) ok) as [r [ord out]].
    destruct (need _ ord out) as [y [hy [mem _]]]. exfalso. apply miss.
    exists y. split;[assumption|]. split;[exact mem|].
    exact (behind m i j y f (Opposite s) hy x keep (valid y hy mem)). }
  subst j.
  assert (sub:Sub m u s).
  { intros x hx mem. unfold eqB,lit. destruct (s x) eqn:y;[reflexivity|].
    exfalso. apply miss. exists x. split;[exact hx|]. split;[exact mem|].
    apply (proj2 (probe_law m f i (Opposite s) x hi hx (differs _ _ _ _ _ valid on hx mem))).
    split;[exact (valid x hx mem)|]. unfold Opposite. rewrite y. reflexivity. }
  split;[reflexivity|]. intros x hx. unfold eqB. destruct (s x) eqn:e.
  - destruct (proj1 (lock_law _ _ _ _ _ _) (proj2 (proj2 essential) x hx e))
      as [a [l [p only]]].
    assert (sole:Alone t k m d f i a).
    { split;[assumption|]. split;[assumption|]. intros y hy diff pass.
      exact (proj1 (proj1 (gone _ _ _) (only y hy diff pass))). }
    destruct (proj1 (touch_law t k m d f i u (conj ok (conj hi on)) valid) need a sole)
      as [y [hy [member pass]]].
    pose proof (differs _ _ _ _ _ valid on hy member) as diff.
    pose proof (proj2 (proj1 (gone _ _ _) (only y hy diff pass))) as z.
    pose proof (sub y hy member) as holds. unfold eqB,lit in holds.
    unfold Erase,andB,notB,sameN in z. rewrite holds in z.
    assert (x=y) by (apply Nat.eqb_eq,Bool.negb_false_iff;exact z). subst y. exact member.
  - destruct (u x) eqn:v;[|reflexivity]. specialize (sub x hx v). unfold eqB,lit in sub. congruence.
Qed.

Theorem removal_law : RemovalLaw.
Proof.
  intros t k m d f i s focus essential finish.
  pose proof (proj1 (proj2 (proj2 (avoid_law _ _ _ _ _ _ _ focus (proj1 essential)))) finish) as yes.
  pose proof (proj1 (proj2 essential)) as no. unfold eqB,off,lit in no,yes. congruence.
Qed.

Theorem complete_law : CompleteLaw.
Proof.
  intros t k m d f r ok ord. split.
  - intros finish i hi kept s group.
    pose proof (group_law t k m d f i s (conj ok (conj hi kept)) (proj1 group)) as h.
    exact (proj2 h (proj1 (proj2 group)) r ord finish).
  - intro checks. apply (proj2 (receipt_law _ _ _ _ _ _ ord)). split;[exact (proj1 ok)|].
    intros i hi kept. set (s:=(fun j => negb (f j) && negb (r j <? r i)) : Mark).
    assert (valid:Group m f s).
    { intros j _ h. unfold s in h. apply Bool.andb_true_iff in h.
      apply Bool.negb_true_iff. exact (proj1 h). }
    assert (here:Focus t k m d f i) by exact (conj ok (conj hi kept)).
    assert (yes:Gate t k m d f i s=true).
    { destruct (Gate t k m d f i s) eqn:v;[reflexivity|].
      pose proof (proj2 (group_law _ _ _ _ _ _ _ here valid) v) as req.
      destruct (sub_law _ _ _ _ _ _ _ here valid req) as [u [sub c]].
      destruct (checks i hi kept u c) as [j [hj [on prior]]].
      pose proof (sub j hj on) as late. unfold eqB,lit,s in late.
      rewrite (proj2 (Nat.ltb_lt _ _) prior),Bool.andb_false_r in late. discriminate. }
    destruct (proj1 (lock_law _ _ _ _ _ _) yes) as [a [l [u only]]].
    exists a. split.
    + split;[exact l|]. split;[exact u|]. intros j hj diff p.
      exact (proj1 (proj1 (gone _ _ _) (only _ hj diff p))).
    + intros j hj diff p.
      destruct (proj1 (gone _ _ _) (only _ hj diff p)) as [y z].
      unfold s in z. rewrite y in z. apply Nat.ltb_lt,Bool.negb_false_iff. exact z.
Qed.

Lemma early_dec m r i s : EarlierOne m r i s \/ ~EarlierOne m r i s.
Proof.
  destruct (anyIndex m (fun j => s j && (r j <? r i))) eqn:u.
  - left. apply any_ok in u. destruct u as [j [l yes]]. apply Bool.andb_true_iff in yes.
    exists j. exact (conj l (conj (proj1 yes) (proj1 (Nat.ltb_lt _ _) (proj2 yes)))).
  - right. rewrite not_exists in u. intros [j [l [y z]]].
    specialize (u j l). rewrite y,(proj2 (Nat.ltb_lt _ _) z) in u. discriminate.
Qed.

Theorem depth_law : DepthLaw.
Proof.
  intros t k m d f w ok. split.
  - intros enough i hi on s group.
    pose proof (conj ok (conj hi on)) as focus.
    pose proof (proj1 (avoid_law _ _ _ _ _ _ _ focus (proj1 group))) as ord.
    unfold leN. apply Nat.nlt_ge. intro big. apply (removal_law _ _ _ _ _ _ _ focus group).
    apply (proj2 (enough _ ord)). intros j hj held u valid l req.
    destruct (early_dec m (Avoid m f i s) j u) as [yes|no];[assumption|].
    pose proof (proj2 (one_law _ _ _ _ _ _ _ _ _ focus group hj held valid req no)) as e.
    assert (same:size m s=size m u).
    { apply equal_size. intros x hx. exact (eq_sym (e x hx)). }
    unfold leN in l. lia.
  - intros bound r ord. split.
    + intros done i hi kept s valid l required. exact (required r ord done).
    + intro passes. apply (proj2 (complete_law _ _ _ _ _ _ ok ord)).
      intros i hi kept s group. apply (passes _ hi kept _ (proj1 group) (bound i hi kept s group)).
      apply (proj2 (group_law _ _ _ _ _ _ _ (conj ok (conj hi kept)) (proj1 group))).
      exact (proj1 (proj2 group)).
Qed.

Lemma find_member m s j (l:j<size m s) :
    exists x,x<m /\ s x=true /\ size x s=j.
Proof.
  induction m as [|m ih];cbn [size] in l;[lia|].
  destruct (Nat.lt_ge_cases j (size m s)) as [a|a].
  - destruct (ih a) as [x [hx p]]. exists x. split;[lia|exact p].
  - destruct (s m) eqn:e;[|lia]. exists m. split;[lia|]. split;[assumption|lia].
Qed.

Theorem limit_law : LimitLaw.
Proof.
  intros t k m d f i s focus group.
  set (owns:=fun j b => b<Ways t k /\ exists x,x<m /\ s x=true /\ size x s=j /\
    Accept t d x (Trim t k d i b) /\
    forall y,y<m -> s y=true -> Accept t d y (Trim t k d i b) -> y=x).
  assert (can:forall j,j<size m s -> exists b,owns j b).
  { intros j l. destruct (find_member m s j l) as [x [hx [on pos]]].
    destruct (private_law _ _ _ _ _ _ _ _ focus group hx on) as [b [hb [y a]]].
    exists b. split;[exact hb|]. exists x. exact (conj hx (conj on (conj pos (conj y a)))). }
  destruct (finite_pick owns (size m s) can) as [p data].
  apply (proj1 (capacity_law _ _)). exists p. split.
  - intros j l. exact (proj1 (data j l)).
  - apply (proj2 (label_law _ _)). intros j z lj lz eq.
    destruct (data j lj) as [_ [x [hx [y [pos [pass _]]]]]].
    destruct (data z lz) as [_ [a [_ [_ [v [_ unique]]]]]].
    rewrite eq in pass. specialize (unique x hx y pass). subst a. unfold eqN. lia.
Qed.

Lemma broad_ok t k a : Accept t (Gallery t k) 0 a.
Proof. intros x _ _. reflexivity. Qed.

Lemma match_specialist t k i a :
    Accept t (Gallery t k) (S i) a <-> Accept t (Specialists t k) i a.
Proof.
  unfold Accept,Sub,Support,Gallery,minus,one,zero,notB,sameN,andB.
  replace (S i-1) with i by lia. reflexivity.
Qed.

Lemma gallery_ready t k : FinalOnly t k (S (Ways t k)) (Gallery t k) FirstOnly.
Proof.
  split.
  - intros a _ _. exists 0. split;[apply Nat.lt_0_succ|]. split;[reflexivity|apply broad_ok].
  - intros i _ on. apply Nat.eqb_eq in on. change (i=0) in on. subst i.
    exists (fun _ => false). split;[rewrite nil_size;apply Nat.le_0_l|].
    split;[apply broad_ok|]. intros j _ ne _. apply Nat.eqb_neq. exact (not_eq_sym ne).
Qed.

Lemma all_other_size n : size (S n) AllOthers=n.
Proof. induction n as [|n ih];[reflexivity|]. change (size (S n) AllOthers+1=S n). lia. Qed.

Theorem gallery_law : GalleryLaw.
Proof.
  intros t k.
  assert (focus:Focus t k (S (Ways t k)) (Gallery t k) FirstOnly zero).
  { split;[apply gallery_ready|]. split;[apply Nat.lt_0_succ|reflexivity]. }
  assert (valid:Group (S (Ways t k)) FirstOnly AllOthers).
  { intros j _ has. apply Bool.negb_true_iff. exact has. }
  destruct (EveryQuote.sharp_law t k) as [necessary equal].
  split;[exact focus|]. split;[|apply all_other_size]. split;[exact valid|]. split.
  - unfold Gate,eqB,off.
    destruct (Lock t k (successor (Ways t k)) (Gallery t k) (Live FirstOnly AllOthers) zero) eqn:e;[|reflexivity].
    destruct (proj1 (lock_law _ _ _ _ _ _) e) as [a [l [_ unique]]].
    assert (gen:HitList t one Generalist a).
    { exists 0. split;[apply Nat.lt_0_succ|]. intros x hx on. reflexivity. }
    destruct (proj2 (equal a l) gen) as [j [hj y]].
    pose proof (proj2 (proj1 (gone _ _ _)
      (unique (S j) (proj1 (Nat.succ_lt_mono _ _) hj) ltac:(unfold neN,zero;lia)
        (proj2 (match_specialist t k j a) y)))) as absent.
    discriminate.
  - intros [|j] hj mem;[discriminate|].
    destruct (necessary j (proj2 (Nat.succ_lt_mono _ _) hj)) as [a [l [_ only]]].
    apply (proj2 (lock_law _ _ _ _ _ _)). exists a. split;[assumption|]. split;[apply broad_ok|].
    intros [|x] hx diff pass;[exfalso;apply diff;reflexivity|].
    pose proof (only x (proj2 (Nat.succ_lt_mono _ _) hx) (proj1 (match_specialist _ _ _ _) pass)) as eq.
    unfold eqN in eq. subst x. apply gone. split;[reflexivity|].
    unfold Erase,sameN. rewrite Nat.eqb_refl. reflexivity.
Qed.

Theorem universal_law : UniversalLaw.
Proof.
  intros t k w. split.
  - intro all. destruct (gallery_law t k) as [focus [essential amount]].
    pose proof (proj1 (depth_law _ _ _ _ _ _ (proj1 focus)) (all _ _ _ (proj1 focus))
      0 (proj1 (proj2 focus)) eq_refl _ essential) as upper.
    unfold leN,eqN in *. lia.
  - intros price m d f ok. apply (proj2 (depth_law _ _ _ _ _ _ ok)).
    intros i hi on s essential.
    exact (Nat.le_trans _ _ _ (limit_law _ _ _ _ _ _ _ (conj ok (conj hi on)) essential) price).
Qed.

Theorem seventeen_law : SeventeenLaw.
Proof.
  pose proof (proj1 EveryQuote.example_law) as eq. split;[exact eq|]. split.
  - apply (proj2 (universal_law _ _ _)). rewrite eq. reflexivity.
  - intro bad. apply (proj1 (universal_law _ _ _)) in bad. change (136<=135) in bad. lia.
Qed.
Lemma unit_size i m : size m (fun j => sameN j i)<=1.
Proof.
  pose proof (add_cost (fun _ => false) i m) as cost. rewrite nil_size in cost.
  refine (Nat.le_trans _ _ _ _ cost). apply monotone. intros x hx u.
  apply Bool.orb_true_iff. left. exact u.
Qed.

Lemma single m i j s (l:size m s<=1)
    (a:i<m) (b:j<m) (x:s i=true) (y:s j=true) : i=j.
Proof.
  destruct (Nat.eq_dec i j) as [e|e];[exact e|].
  assert (yes:Erase s i j=true).
  { unfold Erase,sameN,andB,notB. rewrite y,(proj2 (Nat.eqb_neq _ _) e). reflexivity. }
  pose proof (AllPairs.nonempty _ _ _ b yes).
  pose proof (erase_size _ _ _ a x). lia.
Qed.

Theorem pairs_law : PairsLaw.
Proof.
  intros t k m d f r ok. split.
  - intros checks i j hi hj must.
    pose proof (proj1 (forced_law _ _ _ _ _ _ _ ok hi hj) must) as need.
    destruct (side_law _ _ _ _ _ _ _ ok hi hj need) as [on [_ gone']].
    set (s:=fun x => sameN x j).
    assert (group:Group m f s).
    { intros x _ marked. unfold s,sameN,eqB,lit in marked. apply Nat.eqb_eq in marked.
      subst x. exact gone'. }
    assert (required:Required t k m d f i s).
    { intros u ord out. exists j. exact (conj hj (conj (Nat.eqb_refl j) (must u ord out))). }
    destruct (checks i hi on s group (unit_size _ _) required) as [x [_ [member time]]].
    unfold s,sameN,eqB,lit in member. apply Nat.eqb_eq in member. subst x. exact time.
  - intros pairs i hi _ s _ l req.
    destruct (proj1 (reach_law _ _ _ _ _) ok) as [v [ord out]].
    destruct (req _ ord out) as [j [hj [has _]]]. exists j.
    split;[exact hj|]. split;[exact has|]. apply (pairs i j hi hj).
    intros u legal done. destruct (req _ legal done) as [x [hx [mem time]]].
    pose proof (single _ _ _ _ l hj hx has mem). subst x. exact time.
Qed.

Theorem bridge_law : BridgeLaw.
Proof.
  intros t k m d f ok. split;intros a r ord.
  - exact (iff_trans (a r ord) (pairs_law _ _ _ _ _ r ok)).
  - exact (iff_trans (a r ord) (iff_sym (pairs_law _ _ _ _ _ r ok))).
Qed.
