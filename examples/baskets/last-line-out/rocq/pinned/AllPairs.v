From Stdlib Require Import Arith Bool Lia.
Require Import RunNames LineItems EveryQuote DecisionTime.

Definition lower (x y:nat) := x <? y.

Definition Earlier : View -> nat -> Mark :=
fun v i j => orB (lower (v j) (v i)) (andB (sameN (v j) (v i)) (lower j i))
.

Definition Rank : nat -> View -> View :=
fun m v i => size m (Earlier v i)
.

Definition Key : Mark -> nat -> Mark -> View :=
fun f i s j => choose (sameN j i) one
  (choose (f j) three (choose (s j) zero two))
.

Definition Probe : nat -> Mark -> nat -> Mark -> View :=
fun m f i s => Rank m (Key f i s)
.

Definition Still : Mark -> Mark -> Mark :=
fun f s j => orB (f j) (notB (s j))
.

Definition Except : nat -> Mark :=
fun j i => notB (sameN j i)
.

Definition Need : nat -> nat -> nat -> Menu -> Mark -> nat -> Mark :=
fun t k m d f i j => andB (f i)
  (notB (Lock t k m d (Still f (Except j)) i))
.

Definition Must : nat -> nat -> nat -> Menu -> Mark -> nat -> nat -> Prop :=
fun t k m d f i j => allMap (fun r =>
  implies (Order m r) (implies (Ends t k m d r f) (ltN (r j) (r i))))
.

Definition PassesPairs : nat -> nat -> nat -> Menu -> Mark -> View -> Prop :=
fun t k m d f r => allN (fun i => allN (fun j =>
  implies (ltN i m) (implies (ltN j m)
    (implies (Must t k m d f i j) (ltN (r j) (r i))))))
.

Definition TrustPairs : nat -> nat -> nat -> Menu -> Mark -> Prop :=
fun t k m d f => allMap (fun r => implies (Order m r)
  (iffP (Ends t k m d r f) (PassesPairs t k m d f r)))
.

Definition Common : nat -> nat -> nat -> Menu -> Mark -> nat -> Prop :=
fun t k m d f i => someRead (fun a => both (Alone t k m d f i a)
  (allN (fun j => implies (ltN j m) (implies (neN i j)
    (implies (Accept t d j a) (eachMark (fun v =>
      implies (Alone t k m d f i v) (Accept t d j v))))))))
.

Definition Ready : nat -> nat -> nat -> Menu -> Mark -> nat -> bool :=
fun t k m d f i => Lock t k m d (Still f (Need t k m d f i)) i
.

Definition SafeSize : nat -> nat -> nat -> Prop :=
fun t k m => allMenu (fun d => eachMark (fun f =>
  implies (FinalOnly t k m d f) (TrustPairs t k m d f)))
.

Definition Pad : nat -> Menu :=
fun k i x => andB (notB (sameN i zero))
  (sameN x (least k (minus i one)))
.

Definition OrderLaw : Prop :=
allN (fun m => allMap (fun v =>
  Order m (Rank m v)))
.

Definition ProbeLaw : Prop :=
allN (fun m => eachMark (fun f => allN (fun i => eachMark (fun s => allN (fun j =>
  implies (ltN i m) (implies (ltN j m) (implies (neN i j)
   (iffP (ltN (Probe m f i s j) (Probe m f i s i))
     (both (eqB (f j) off) (eqB (s j) lit))))))))))
.

Definition AccessLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  allN (fun i => eachMark (fun s =>
  implies (FinalOnly t k m d f) (implies (ltN i m)
    (iffP (Ends t k m d (Probe m f i s) f)
      (implies (eqB (f i) lit) (eqB (Lock t k m d (Still f s) i) lit)))))))))))
.

Definition SideLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  allN (fun i => allN (fun j =>
  implies (FinalOnly t k m d f) (implies (ltN i m) (implies (ltN j m)
  (implies (eqB (Need t k m d f i j) lit)
    (both (eqB (f i) lit) (both (neN i j) (eqB (f j) off)))))))))))))
.

Definition AvoidLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  allN (fun i => allN (fun j =>
  implies (FinalOnly t k m d f) (implies (ltN i m) (implies (ltN j m)
    (implies (eqB (Need t k m d f i j) off)
      (both (Ends t k m d (Probe m f i (Except j)) f)
        (leN (Probe m f i (Except j) i) (Probe m f i (Except j) j)))))))))))))
.

Definition ForcedLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  allN (fun i => allN (fun j =>
  implies (FinalOnly t k m d f) (implies (ltN i m) (implies (ltN j m)
    (iffP (Must t k m d f i j) (eqB (Need t k m d f i j) lit)))))))))))
.

Definition IntersectionLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  allN (fun i => allN (fun j =>
  implies (FinalOnly t k m d f) (implies (ltN i m) (implies (ltN j m)
    (iffP (Must t k m d f i j)
      (both (eqB (f i) lit) (both (neN i j)
        (eachMark (fun a => implies (Alone t k m d f i a) (Accept t d j a)))))))))))))))
.

Definition EarliestLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  allN (fun i =>
  implies (FinalOnly t k m d f) (implies (ltN i m)
    (PassesPairs t k m d f (Probe m f i (Need t k m d f i))))))))))
.

Definition ExposeLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  allN (fun i =>
  implies (FinalOnly t k m d f) (implies (ltN i m) (implies (eqB (f i) lit)
    (implies (eqB (Ready t k m d f i) off)
      (deny (Ends t k m d (Probe m f i (Need t k m d f i)) f)))))))))))
.

Definition TestLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  implies (FinalOnly t k m d f)
    (iffP (TrustPairs t k m d f)
      (allN (fun i => implies (ltN i m) (implies (eqB (f i) lit) (eqB (Ready t k m d f i) lit))))))))))
.

Definition CommonLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  implies (FinalOnly t k m d f)
    (iffP (TrustPairs t k m d f)
      (allN (fun i => implies (ltN i m) (implies (eqB (f i) lit) (Common t k m d f i))))))))))
.

Definition SafeLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m =>
  implies (either (eqN k zero) (either (leN t k) (leN m (successor k))))
   (SafeSize t k m))))
.

Definition LimitLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m =>
  implies (ltN zero k) (implies (ltN k t) (implies (ltN (successor k) m)
   (both (FinalOnly t k m (Pad k) FirstOnly)
     (both (allN (fun i => allN (fun j => implies (ltN i m) (implies (ltN j m)
        (deny (Must t k m (Pad k) FirstOnly i j))))))
       (deny (TrustPairs t k m (Pad k) FirstOnly)))))))))
.

Definition ThresholdLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m =>
  iffP (SafeSize t k m)
   (either (eqN k zero) (either (leN t k) (leN m (successor k)))))))
.

Definition ThreeLaw : Prop :=
both (SafeSize two one two) (deny (SafeSize two one three))
.

Lemma strict n j s u (incl:forall x,x<n -> s x=true -> u x=true)
    (l:j<n) (a:s j=false) (b:u j=true) : size n s<size n u.
Proof.
  induction n as [|n ih];[lia|].
  assert (small:Sub n s u) by (intros x h;exact (incl x (Nat.lt_lt_succ_r _ _ h))).
  cbn [size]. destruct (Nat.eq_dec j n) as [->|e].
  - rewrite a,b. pose proof (monotone _ _ _ small). lia.
  - specialize (ih small ltac:(lia)). specialize (incl n (Nat.lt_succ_diag_r _)).
    destruct (s n),(u n);lia.
Qed.

Lemma lex v i j : Earlier v i j=true <-> v j<v i \/ (v j=v i /\ j<i).
Proof.
  unfold Earlier,orB,lower,andB,sameN.
  rewrite Bool.orb_true_iff,Bool.andb_true_iff,!Nat.ltb_lt,Nat.eqb_eq. reflexivity.
Qed.

Lemma prior m i j v (l:j<m) (key:v j<v i \/ (v j=v i /\ j<i)) : Rank m v j<Rank m v i.
Proof.
  apply (strict m j).
  - intros x hx p. apply lex in p. apply lex. lia.
  - exact l.
  - unfold Earlier,lower,orB,andB,sameN. destruct (v j<?v j) eqn:y.
    + apply Nat.ltb_lt in y. lia.
    + rewrite Nat.ltb_irrefl,Nat.eqb_refl. reflexivity.
  - apply lex. exact key.
Qed.

Theorem order_law : OrderLaw.
Proof.
  intros m v. split.
  - intros i hi. unfold ltN,Rank. refine (Nat.lt_le_trans _ (size m (fun _ => true)) _ _ (count_bound _ _)).
    apply (strict m i);try assumption;try reflexivity.
    unfold Earlier,orB,andB,sameN,lower. rewrite !Nat.ltb_irrefl,Nat.eqb_refl. reflexivity.
  - intros i j hi hj e. unfold eqN in *. destruct (Nat.lt_trichotomy i j) as [l|[l|l]].
    + destruct (Nat.lt_ge_cases (v j) (v i)) as [u|u].
      * pose proof (prior m i j v hj ltac:(lia)). lia.
      * pose proof (prior m j i v hi ltac:(lia)). lia.
    + exact l.
    + destruct (Nat.lt_ge_cases (v i) (v j)) as [u|u].
      * pose proof (prior m j i v hi ltac:(lia)). lia.
      * pose proof (prior m i j v hj ltac:(lia)). lia.
Qed.

Lemma first m f i s : Order m (Probe m f i s).
Proof. apply order_law. Qed.

Lemma key_first f i s : Key f i s i=1.
Proof. unfold Key,choose,sameN. rewrite Nat.eqb_refl. reflexivity. Qed.

Lemma last_key i j (f s:Mark) (ne:i<>j) : Key f i s j=(if f j then 3 else if s j then 0 else 2).
Proof.
  unfold Key,choose,sameN. rewrite (proj2 (Nat.eqb_neq j i) ltac:(lia)). reflexivity.
Qed.

Theorem probe_law : ProbeLaw.
Proof.
  intros m f i s j hi hj ne. unfold iffP,ltN,both,eqB,lit,off,Probe.
  pose proof (key_first f i s) as x. pose proof (last_key i j f s ne) as y.
  destruct (f j),(s j);
    destruct (Nat.lt_ge_cases (Key f i s j) (Key f i s i)) as [a|a].
  all: try (pose proof (prior m i j (Key f i s) hj (or_introl a));intuition lia).
  all: try (pose proof (prior m j i (Key f i s) hi ltac:(lia));intuition lia).
  all: intuition lia.
Qed.

Lemma behind m i j x f s (lx:x<m) (other:i<>j) (yes:f j=true) (no:f x=false) :
    Probe m f i s x < Probe m f i s j.
Proof.
  apply prior;[exact lx|]. left. rewrite (last_key _ _ _ _ other),yes.
  destruct (Nat.eq_dec i x) as [->|e].
  - rewrite key_first. lia.
  - rewrite (last_key _ _ _ _ e),no. destruct (s x);lia.
Qed.

Lemma still_off f s j : Still f s j=false <-> f j=false /\ s j=true.
Proof. unfold Still,notB,orB. rewrite Bool.orb_false_iff,Bool.negb_false_iff. reflexivity. Qed.

Lemma safe t k m i d s f (why:Lock t k m d (Still f s) i=true) :
    exists a,Alone t k m d f i a /\
       forall j,j<m -> i<>j -> Accept t d j a -> s j=true.
Proof.
  destruct (proj1 (lock_law _ _ _ _ _ _) why) as [a [l [u only]]].
  exists a. split.
  - split;[assumption|]. split;[assumption|]. intros j hj ne p.
    exact (proj1 (proj1 (still_off _ _ _) (only _ hj ne p))).
  - intros j hj ne p. exact (proj2 (proj1 (still_off _ _ _) (only _ hj ne p))).
Qed.

Theorem access_law : AccessLaw.
Proof.
  intros t k m d f i s ok hi. pose proof (first m f i s) as ord. split.
  - intros done kept.
    destruct (proj2 (proj1 (receipt_law _ _ _ _ _ _ ord) done) i hi kept)
      as [a [[l [u _]] time]].
    apply (proj2 (lock_law _ _ _ _ _ _)). exists a. split;[assumption|]. split;[assumption|].
    intros j hj ne p. apply still_off.
    exact (proj1 (probe_law m f i s j hi hj ne) (time j hj ne p)).
  - intro early. apply (proj2 (receipt_law _ _ _ _ _ _ ord)). split;[exact (proj1 ok)|].
    intros j hj kept. destruct (Nat.eq_dec i j) as [e|e].
    + subst j. destruct (safe _ _ _ _ _ _ _ (early kept)) as [a [alone go]].
      exists a. split;[exact alone|]. intros x hx ne p.
      apply (proj2 (probe_law m f i s x hi hx ne)).
      exact (conj (proj2 (proj2 alone) x hx ne p) (go x hx ne p)).
    + destruct (proj2 ok _ hj kept) as [a alone].
      exists a. split;[exact alone|]. intros x hx ne p.
      exact (behind _ _ _ _ f s hx e kept (proj2 (proj2 alone) x hx ne p)).
Qed.

Lemma except_ok t k m i j d f a (good:Alone t k m d f i a) (avoid:i<>j -> ~ Accept t d j a) :
    Lock t k m d (Still f (Except j)) i=true.
Proof.
  apply (proj2 (lock_law _ _ _ _ _ _)). exists a.
  split;[exact (proj1 good)|]. split;[exact (proj1 (proj2 good))|].
  intros x hx ne p. apply still_off. split;[exact (proj2 (proj2 good) x hx ne p)|].
  unfold Except,notB,sameN. apply Bool.negb_true_iff,Nat.eqb_neq.
  intro e. subst x. exact (avoid ne p).
Qed.

Lemma unpack t k m i j d f (e:Need t k m d f i j=true) :
    f i=true /\ Lock t k m d (Still f (Except j)) i=false.
Proof. unfold Need,andB,notB in e. rewrite Bool.andb_true_iff,Bool.negb_true_iff in e. exact e. Qed.

Theorem side_law : SideLaw.
Proof.
  intros t k m d f i j ok hi hj need. destruct (unpack _ _ _ _ _ _ _ need) as [on no].
  destruct (proj2 ok _ hi on) as [a p]. split;[assumption|].
  assert (ne:i<>j).
  { intro e. pose proof (except_ok _ _ _ _ j _ _ _ p ltac:(intros;contradiction)). congruence. }
  split;[exact ne|]. unfold eqB,off. destruct (f j) eqn:y;[|reflexivity].
  assert (avoid:i<>j -> ~ Accept t d j a).
  { intros diff yes. pose proof (proj2 (proj2 p) j hj diff yes) as a1. unfold eqB,off in a1. congruence. }
  pose proof (except_ok _ _ _ _ _ _ _ _ p avoid). congruence.
Qed.

Theorem avoid_law : AvoidLaw.
Proof.
  intros t k m d f i j ok hi hj no. split.
  - apply (proj2 (access_law _ _ _ _ _ _ _ ok hi)). intro yes.
    unfold eqB,Need,andB,off,notB in no. rewrite yes in no. apply Bool.negb_false_iff. exact no.
  - unfold leN. apply Nat.nlt_ge. intro less.
    assert (ne:i<>j) by (intro;subst;lia).
    pose proof (proj2 (proj1 (probe_law m f i (Except j) j hi hj ne) less)) as v.
    unfold eqB,Except,notB,sameN,lit in v. rewrite Nat.eqb_refl in v. discriminate.
Qed.

Lemma cannot_avoid t k m i j d f a (req:Need t k m d f i j=true)
    (good:Alone t k m d f i a) : Accept t d j a.
Proof.
  destruct (Reads t d j a) eqn:v;[exact (proj1 (read_law _ _ _ _) v)|].
  pose proof (proj2 (unpack _ _ _ _ _ _ _ req)) as z.
  assert (x:i<>j -> ~Accept t d j a).
  { intros _n yes. pose proof (proj2 (read_law _ _ _ _) yes) as y. unfold eqB,lit in y. congruence. }
  pose proof (except_ok _ _ _ _ _ _ _ _ good x). congruence.
Qed.

Theorem forced_law : ForcedLaw.
Proof.
  intros t k m d f i j ok hi hj. split.
  - intro must. unfold eqB,lit. destruct (Need t k m d f i j) eqn:e;[reflexivity|].
    destruct (avoid_law t k m d f i j ok hi hj e) as [run inv].
    specialize (must _ (first _ _ _ _) run). unfold ltN in must. unfold leN in inv. lia.
  - intros need r ord out. destruct (side_law _ _ _ _ _ _ _ ok hi hj need) as [held [ne _]].
    destruct (proj2 (proj1 (receipt_law _ _ _ _ _ _ ord) out) i hi held) as [a [alone time]].
    exact (time j hj ne (cannot_avoid _ _ _ _ _ _ _ _ need alone)).
Qed.

Theorem intersection_law : IntersectionLaw.
Proof.
  intros t k m d f i j ok hi hj. pose proof (forced_law t k m d f i j ok hi hj) as cond.
  split.
  - intro must. destruct (side_law _ _ _ _ _ _ _ ok hi hj (proj1 cond must)) as [held [ne _]].
    split;[exact held|]. split;[exact ne|]. intros a h.
    exact (cannot_avoid _ _ _ _ _ _ _ _ (proj1 cond must) h).
  - intros [held [diff same]] r ord out.
    destruct (proj2 (proj1 (receipt_law _ _ _ _ _ _ ord) out) i hi held) as [a [alone time]].
    exact (time j hj diff (same a alone)).
Qed.

Theorem earliest_law : EarliestLaw.
Proof.
  intros t k m d f i ok hi u j hu hj must.
  pose proof (proj1 (forced_law _ _ _ _ _ _ _ ok hu hj) must) as need.
  destruct (side_law _ _ _ _ _ _ _ ok hu hj need) as [held [ne no]].
  destruct (Nat.eq_dec i u) as [e|e].
  - subst u. exact (proj2 (probe_law _ _ _ _ _ hi hj ne) (conj no need)).
  - exact (behind _ _ _ _ _ _ hj e held no).
Qed.

Theorem expose_law : ExposeLaw.
Proof.
  intros t k m d f i ok hi on no e.
  pose proof (proj1 (access_law _ _ _ _ _ _ _ ok hi) e on) as yes.
  unfold eqB,off,lit,Ready in no,yes. congruence.
Qed.

Theorem test_law : TestLaw.
Proof.
  intros t k m d f ok. split.
  - intros trust i hi kept.
    pose proof (proj2 (trust _ (first _ _ _ _)) (earliest_law _ _ _ _ _ i ok hi)) as x.
    exact (proj1 (access_law _ _ _ _ _ _ _ ok hi) x kept).
  - intros yes r ord. split.
    + intros e i j hi hj must. exact (must r ord e).
    + intro all. apply (proj2 (receipt_law _ _ _ _ _ _ ord)). split;[exact (proj1 ok)|].
      intros i hi kept. destruct (safe _ _ _ _ _ _ _ (yes i hi kept)) as [a [alone go]].
      exists a. split;[exact alone|]. intros j hj ne pass.
      apply (all i j hi hj). exact (proj2 (forced_law _ _ _ _ _ _ _ ok hi hj) (go j hj ne pass)).
Qed.

Theorem common_law : CommonLaw.
Proof.
  intros t k m d f ok. split.
  - intros trust i hi kept.
    pose proof (proj1 (test_law _ _ _ _ _ ok) trust i hi kept) as y.
    destruct (safe _ _ _ _ _ _ _ y) as [a [alone go]].
    exists a. split;[exact alone|]. intros j hj ne pass v u.
    exact (cannot_avoid _ _ _ _ _ _ _ _ (go j hj ne pass) u).
  - intro every. apply (proj2 (test_law _ _ _ _ _ ok)).
    intros i hi kept. destruct (every i hi kept) as [a [alone contains]].
    apply (proj2 (lock_law _ _ _ _ _ _)). exists a.
    split;[exact (proj1 alone)|]. split;[exact (proj1 (proj2 alone))|].
    intros j hj ne pass.
    pose proof (proj2 (intersection_law _ _ _ _ _ _ _ ok hi hj) (conj kept (conj ne (contains j hj ne pass)))) as must.
    apply still_off. exact (conj (proj2 (proj2 alone) j hj ne pass)
      (proj1 (forced_law _ _ _ _ _ _ _ ok hi hj) must)).
Qed.

Lemma add_cost a x t : size t (fun y => sameN y x || a y) <= size t a + 1.
Proof.
  induction t as [|t ih];[apply Nat.le_0_l|]. cbn [size].
  destruct (Nat.eq_dec t x) as [e|ne].
  - subst x. assert (eq:size t (fun y => sameN y t || a y) <= size t a).
    { apply monotone. intros y l u. unfold sameN in u.
      rewrite (proj2 (Nat.eqb_neq y t) ltac:(unfold ltN in l;lia)) in u. exact u. }
    unfold sameN in *. rewrite Nat.eqb_refl. cbn [orb]. lia.
  - unfold sameN in *. rewrite (proj2 (Nat.eqb_neq _ _) ne). cbn [orb]. lia.
Qed.

Lemma nonempty n a x (hx:x<n) (mark:a x=true) : 0<size n a.
Proof.
  induction n as [|n ih];[lia|]. cbn [size]. destruct (Nat.eq_dec x n) as [->|ne].
  - rewrite mark. lia.
  - specialize (ih ltac:(lia)). lia.
Qed.

Lemma separate_line t k m i j d f (on:f i=true) (hj:j<m) (ne:i<>j)
    (v:Still f (Need t k m d f i) j=true)
    (ok:FinalOnly t k m d f) (hi:i<m) :
    exists x,x<t /\ Support d i x=true /\ d j x=true /\ 0<k.
Proof.
  assert (no:Need t k m d f i j=false).
  { destruct (Need t k m d f i j) eqn:e;[|reflexivity].
    pose proof (proj2 (proj2 (side_law _ _ _ _ _ _ _ ok hi hj e))) as gone.
    pose proof (proj2 (still_off _ _ _) (conj gone e)) as none. congruence. }
  assert (u:Lock t k m d (Still f (Except j)) i=true).
  { unfold Need,andB in no. rewrite on in no. apply Bool.negb_false_iff. exact no. }
  destruct (proj1 (lock_law _ _ _ _ _ _) u) as [a [l [b p]]].
  assert (bad:Reads t d j a=false).
  { destruct (Reads t d j a) eqn:e;[|reflexivity].
    pose proof (proj2 (proj1 (still_off _ _ _) (p _ hj ne (proj1 (read_law _ _ _ _) e)))) as y.
    unfold Except,notB,sameN in y. rewrite Nat.eqb_refl in y. discriminate. }
  unfold Reads,notB in bad. apply Bool.negb_false_iff,any_ok in bad.
  destruct bad as [x [hx yes]]. apply Bool.andb_true_iff in yes. destruct yes as [mark miss].
  exists x. split;[exact hx|]. split;[exact (b x hx mark)|]. split;[exact miss|].
  exact (Nat.lt_le_trans _ _ _ (nonempty _ _ _ hx mark) l).
Qed.

Lemma sparse t k m i d f (ok:FinalOnly t k m d f) (hi:i<m) (on:f i=true) n (hn:n<=m) :
    exists a,Accept t d i a /\ size t a+(if i<?n then 1 else 0)<=n /\
      (k=0 -> size t a=0) /\
      forall j,j<n -> i<>j -> Still f (Need t k m d f i) j=true -> ~Accept t d j a.
Proof.
  induction n as [|n ih].
  - exists (fun _ => false). split;[intros x hx h;discriminate|].
    rewrite nil_size. destruct (Nat.ltb_spec0 i 0);[lia|]. split;[lia|].
    split;[trivial|intros;lia].
  - destruct (ih ltac:(lia)) as [a [good [cost [base old]]]].
    destruct (Nat.eq_dec i n) as [e|diff].
    + exists a. split;[assumption|]. split.
      * destruct (Nat.ltb_spec0 i n),(Nat.ltb_spec0 i (S n));lia.
      * split;[exact base|]. intros j hj ne alive. apply old;try assumption;lia.
    + destruct (Still f (Need t k m d f i) n) eqn:live.
      * destruct (separate_line _ _ _ _ _ _ _ on hn diff live ok hi) as [x [hx [matchX [miss pos]]]].
        exists (fun y => sameN y x || a y). split.
        -- intros y hy used. apply Bool.orb_true_iff in used. destruct used as [eq|v].
           ++ apply Nat.eqb_eq in eq. subst y. exact matchX.
           ++ exact (good y hy v).
        -- split.
           ++ pose proof (add_cost a x t). destruct (Nat.ltb_spec0 i n),(Nat.ltb_spec0 i (S n));lia.
           ++ split;[lia|]. intros j hj ne alive pass.
              destruct (Nat.eq_dec j n) as [->|e].
              ** specialize (pass x hx ltac:(unfold sameN,eqB,lit;rewrite Nat.eqb_refl;reflexivity)).
                 unfold eqB,Support,notB,lit in pass. rewrite miss in pass. discriminate.
              ** apply (old j ltac:(lia) ne alive).
                 intros y hy yes. apply pass;[assumption|]. apply Bool.orb_true_iff. right. assumption.
      * exists a. split;[exact good|]. split.
        -- destruct (Nat.ltb_spec0 i n),(Nat.ltb_spec0 i (S n));lia.
        -- split;[exact base|]. intros j hj ne alive.
           destruct (Nat.eq_dec j n) as [->|e];[congruence|]. exact (old j ltac:(lia) ne alive).
Qed.

Theorem safe_law : SafeLaw.
Proof.
  intros t k m boundary d f ok. apply (proj2 (test_law _ _ _ _ _ ok)). intros i hi on.
  destruct (sparse _ _ _ _ _ _ ok hi on m (Nat.le_refl _)) as [a [matchA [cost [base beat]]]].
  apply (proj2 (lock_law _ _ _ _ _ _)). exists a. split.
  - pose proof (count_bound a t). unfold either,eqN,leN,zero,successor in boundary.
    unfold leN. rewrite (proj2 (Nat.ltb_lt _ _) hi) in cost. lia.
  - split;[exact matchA|]. intros j hj ne p.
    unfold eqB,off. destruct (Still f (Need t k m d f i) j) eqn:e;[|reflexivity].
    exfalso. exact (beat j hj ne e p).
Qed.

Lemma pad_pass k t a : Accept t (Pad k) 0 a.
Proof. intros x hx u. reflexivity. Qed.

Lemma pad_final k t m (hm:0<m) : FinalOnly t k m (Pad k) FirstOnly.
Proof.
  split.
  - intros a u v. exists 0. split;[assumption|]. split;[reflexivity|apply pad_pass].
  - intros i hi yes. unfold FirstOnly,eqB,sameN,lit,zero in yes. apply Nat.eqb_eq in yes. subst i.
    exists (fun _ => false). split;[rewrite nil_size;apply Nat.le_0_l|].
    split;[apply pad_pass|]. intros j hj ne p. apply Nat.eqb_neq.
    unfold neN in ne. exact (not_eq_sym ne).
Qed.

Lemma skip_rival k t m (pos:0<k) (space:k<t) j (ne:0<>j) :
    Lock t k m (Pad k) (Still FirstOnly (Except j)) 0=true.
Proof.
  set (x:=Nat.min k (j-1)). assert (lo:x<t) by (unfold x;lia).
  set (a:=fun y => sameN y x).
  assert (cost:size t a<=1).
  { pose proof (add_cost (fun _ => false) x t) as h.
    rewrite nil_size in h. refine (Nat.le_trans _ _ _ _ h).
    apply monotone. intros i hi u. apply Bool.orb_true_iff. left. exact u. }
  assert (no:~Accept t (Pad k) j a).
  { intro p. specialize (p x lo (Nat.eqb_refl x)).
    unfold eqB,Support,Pad,sameN,lit,zero,notB,andB,least,minus,one in p.
    fold x in p. rewrite (proj2 (Nat.eqb_neq j 0) ltac:(lia)),Nat.eqb_refl in p. discriminate. }
  apply (except_ok t k m 0 j (Pad k) FirstOnly a);[|exact (fun _ => no)].
  split;[unfold leN;lia|]. split;[apply pad_pass|]. intros i hi diff p.
  apply Nat.eqb_neq. exact (not_eq_sym diff).
Qed.

Lemma no_pairs k t m (pos:0<k) (space:k<t)
    (ok:FinalOnly t k m (Pad k) FirstOnly) i j (hi:i<m) (hj:j<m) :
    ~Must t k m (Pad k) FirstOnly i j.
Proof.
  intro forced.
  pose proof (proj1 (forced_law _ _ _ _ _ _ _ ok hi hj) forced) as need.
  destruct (side_law _ _ _ _ _ _ _ ok hi hj need) as [yes [ne _]].
  apply Nat.eqb_eq in yes. change (i=0) in yes. subst i.
  pose proof (proj2 (unpack _ _ _ _ _ _ _ need)).
  pose proof (skip_rival k t m pos space j ne). congruence.
Qed.

Lemma front_size n l a (h:l<=n) (p:forall x,x<l -> a x=true) : l<=size n a.
Proof.
  revert l h p. induction n as [|n ih];intros l h p;[lia|]. cbn [size].
  destruct (Nat.le_gt_cases l n) as [u|u].
  - specialize (ih l u p). lia.
  - specialize (ih n (Nat.le_refl _) ltac:(intros;apply p;lia)). rewrite (p n u). lia.
Qed.

Theorem limit_law : LimitLaw.
Proof.
  intros t k m pos space many. unfold ltN,zero,successor in pos,space,many.
  pose proof (pad_final k t m ltac:(lia)) as ok.
  split;[exact ok|]. split;[exact (no_pairs _ _ _ pos space ok)|]. intro trust.
  assert (identity:Order m Forward) by (split;[intros i l;exact l|intros i j hi hj e;exact e]).
  assert (feasible:Ends t k m (Pad k) Forward FirstOnly).
  { apply (proj2 (trust Forward identity)). intros i j hi hj p. exfalso.
    exact (no_pairs _ _ _ pos space ok i j hi hj p). }
  pose proof (proj1 (receipt_law _ _ _ _ _ _ identity) feasible) as cert.
  destruct (proj2 cert 0 ltac:(unfold ltN;lia) eq_refl) as [a [[small _] prior]].
  assert (every:forall x,x<S k -> a x=true).
  { intros x l. destruct (a x) eqn:u;[reflexivity|].
    assert (pass:Accept t (Pad k) (S x) a).
    { intros y hy on. unfold eqB,lit in on.
      assert (diff:y<>x) by (intro;subst;congruence).
      unfold eqB,Support,notB,Pad,least,minus,sameN,zero,one,lit,andB.
      replace (S x-1) with x by lia. rewrite Nat.min_r by lia.
      rewrite (proj2 (Nat.eqb_neq _ _) diff). reflexivity. }
    specialize (prior (S x) ltac:(unfold ltN;lia) ltac:(unfold neN;lia) pass).
    unfold ltN,Forward in prior. lia. }
  pose proof (front_size t (S k) a space every). unfold leN in small. lia.
Qed.

Theorem threshold_law : ThresholdLaw.
Proof.
  intros t k m. split;[|apply safe_law]. intro safe.
  unfold either,eqN,leN,zero,successor.
  destruct (Nat.eq_dec k 0) as [e|e];[left;exact e|]. right.
  destruct (Nat.le_gt_cases t k) as [x|x];[left;assumption|]. right.
  destruct (Nat.le_gt_cases m (S k)) as [y|y];[assumption|].
  destruct (limit_law t k m ltac:(unfold ltN,zero;lia) x y) as [ok [_ no]].
  exfalso. exact (no (safe _ _ ok)).
Qed.

Theorem three_law : ThreeLaw.
Proof.
  split.
  - apply safe_law. right. right. reflexivity.
  - intro h. apply (proj1 (threshold_law two one three)) in h.
    unfold either,eqN,zero,one,two,three,leN,successor in h. lia.
Qed.
