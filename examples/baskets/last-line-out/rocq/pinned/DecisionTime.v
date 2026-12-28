From Stdlib Require Import Arith Bool Lia.
Require Import RunNames LineItems EveryQuote.

Fixpoint anyIndex (n:nat) (p:Mark) : bool :=
  match n with 0 => false | S u => anyIndex u p || p u end.

Fixpoint ticks (step:nat -> Mark -> Mark) (n:nat) : Mark :=
  match n with 0 => fun _ => true | S u => step u (ticks step u) end.

Definition minus (a b:nat) := a-b.
Definition bitIf (b yes no:bool) := if b then yes else no.

Definition Order : nat -> View -> Prop :=
fun m r => both (Fits m m r) (Separate m r)
.

Definition Accept : nat -> Menu -> nat -> Mark -> Prop :=
fun t d i a => EveryQuote.Sub t a (Support d i)
.

Definition Reads : nat -> Menu -> nat -> Mark -> bool :=
fun t d i a => notB (anyIndex t (fun x => andB (a x) (d i x)))
.

Definition Other : nat -> nat -> Menu -> Mark -> nat -> Mark -> bool :=
fun t m d s i a => anyIndex m (fun j =>
  andB (s j) (andB (notB (sameN i j)) (Reads t d j a)))
.

Definition Lock : nat -> nat -> nat -> Menu -> Mark -> nat -> bool :=
fun t k m d s i => anyIndex (Ways t k) (fun b =>
  notB (Other t m d s i (Trim t k d i b)))
.

Definition Step : nat -> nat -> nat -> Menu -> View -> nat -> Mark -> Mark :=
fun t k m d r q s i => bitIf (sameN (r i) q) (Lock t k m d s i) (s i)
.

Definition Trace : nat -> nat -> nat -> Menu -> View -> nat -> Mark :=
fun t k m d r => ticks (Step t k m d r)
.

Definition Ends : nat -> nat -> nat -> Menu -> View -> Mark -> Prop :=
fun t k m d r f => allN (fun i => implies (ltN i m)
  (eqB (Trace t k m d r m i) (f i)))
.

Definition Covers : nat -> nat -> nat -> Menu -> Mark -> Prop :=
fun t k m d f => eachMark (fun a => implies (leN (size t a) k)
  (implies (HitList t m d a) (someN (fun j =>
    both (ltN j m) (both (eqB (f j) lit) (Accept t d j a))))))
.

Definition Alone : nat -> nat -> nat -> Menu -> Mark -> nat -> Mark -> Prop :=
fun t k m d s i a => both (leN (size t a) k) (both (Accept t d i a)
  (allN (fun j => implies (ltN j m) (implies (neN i j)
    (implies (Accept t d j a) (eqB (s j) off))))))
.

Definition Timely : nat -> nat -> nat -> Menu -> View -> Mark -> nat -> Mark -> Prop :=
fun t k m d r f i a => both (Alone t k m d f i a)
  (allN (fun j => implies (ltN j m) (implies (neN i j)
    (implies (Accept t d j a) (ltN (r j) (r i))))))
.

Definition Receipt : nat -> nat -> nat -> Menu -> View -> Mark -> Prop :=
fun t k m d r f => both (Covers t k m d f)
  (allN (fun i => implies (ltN i m) (implies (eqB (f i) lit)
    (someRead (fun a => Timely t k m d r f i a)))))
.

Definition FinalOnly : nat -> nat -> nat -> Menu -> Mark -> Prop :=
fun t k m d f => both (Covers t k m d f)
  (allN (fun i => implies (ltN i m) (implies (eqB (f i) lit)
    (someRead (fun a => Alone t k m d f i a)))))
.

Definition Relax : nat -> View -> View -> Mark -> Prop :=
fun m r u f => allN (fun i => allN (fun j =>
  implies (ltN i m) (implies (ltN j m) (implies (eqB (f i) lit)
    (implies (eqB (f j) off) (implies (ltN (r j) (r i)) (ltN (u j) (u i))))))))
.

Definition Sweep : nat -> Mark -> View :=
fun m f i => choose (f i) (minus m (successor (size i f)))
  (minus i (size i f))
.

Definition Compact : nat -> nat -> nat -> Menu -> View -> Mark -> Prop :=
fun t k m d r f => both (Covers t k m d f)
  (allN (fun i => implies (ltN i m) (implies (eqB (f i) lit)
    (someN (fun b => both (ltN b (Ways t k)) (Timely t k m d r f i (Trim t k d i b)))))))
.

Definition TwoRows : Menu :=
fun i x => andB (sameN i one) (sameN x one)
.

Definition FirstOnly : Mark :=
fun i => sameN i zero
.

Definition Cut : Mark :=
fun x => sameN x one
.

Definition Forward : View :=
fun i => i
.

Definition Backward : View :=
fun i => minus one i
.

Definition ReadLaw : Prop :=
allN (fun t => allMenu (fun d => allN (fun i => eachMark (fun a =>
  iffP (eqB (Reads t d i a) lit) (Accept t d i a)))))
.

Definition LockLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun s =>
  allN (fun i =>
  iffP (eqB (Lock t k m d s i) lit)
    (someRead (fun a => Alone t k m d s i a))))))))
.

Definition ReplacementLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun s =>
  allN (fun i => eachMark (fun a =>
  implies (eqB (Lock t k m d s i) off) (implies (leN (size t a) k)
    (implies (Accept t d i a) (someN (fun j => both (ltN j m)
      (both (neN i j) (both (eqB (s j) lit) (Accept t d j a))))))))))))))
.

Definition PendingLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => allMap (fun r =>
  allN (fun q => allN (fun i =>
  implies (leN q (r i)) (eqB (Trace t k m d r q i) lit))))))))
.

Definition FixedLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => allMap (fun r =>
  allN (fun q => allN (fun i =>
  implies (ltN (r i) q)
    (eqB (Trace t k m d r q i) (Lock t k m d (Trace t k m d r (r i)) i)))))))))
.

Definition StageLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => allMap (fun r =>
  eachMark (fun f => allN (fun q => allN (fun i =>
  implies (Ends t k m d r f) (implies (ltN i m)
    (implies (leN q m) (iffP (eqB (Trace t k m d r q i) off)
      (both (eqB (f i) off) (ltN (r i) q)))))))))))))
.

Definition CarryLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => allMap (fun r =>
  allN (fun q =>
  implies (Separate m r) (Covers t k m d (Trace t k m d r q))))))))
.

Definition ReceiptLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => allMap (fun r =>
  eachMark (fun f =>
  implies (Order m r) (iffP (Ends t k m d r f) (Receipt t k m d r f))))))))
.

Definition UniqueLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => allMap (fun r =>
  eachMark (fun f => eachMark (fun s =>
  implies (Order m r) (implies (Receipt t k m d r f)
    (implies (Receipt t k m d r s)
      (allN (fun i => implies (ltN i m) (eqB (f i) (s i)))))))))))))
.

Definition RelaxLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => allMap (fun r =>
  eachMark (fun f => allMap (fun u =>
  implies (Order m r) (implies (Order m u) (implies (Relax m r u f)
    (implies (Ends t k m d r f) (Ends t k m d u f)))))))))))
.

Definition SweepLaw : Prop :=
allN (fun m => eachMark (fun f =>
  both (Order m (Sweep m f))
    (allMap (fun r => Relax m r (Sweep m f) f))))
.

Definition ReachLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  iffP (FinalOnly t k m d f)
    (someMap (fun r => both (Order m r) (Ends t k m d r f))))))))
.

Definition CanonicalLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  iffP (FinalOnly t k m d f) (Ends t k m d (Sweep m f) f))))))
.

Definition TieLaw : Prop :=
both (Fits two two (fun _ => zero))
  (deny (Covers zero zero two Generalist
    (Trace zero zero two Generalist (fun _ => zero) two)))
.

Definition CompactLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => allMap (fun r =>
  eachMark (fun f =>
  iffP (Receipt t k m d r f) (Compact t k m d r f)))))))
.

Definition PlateLaw : Prop :=
both (Ends two one two TwoRows Forward FirstOnly)
  (both (Ends two one two TwoRows Backward FirstOnly)
    (both (Alone two one two TwoRows FirstOnly zero FirstOnly)
      (both (deny (Timely two one two TwoRows Forward FirstOnly zero FirstOnly))
        (both (Timely two one two TwoRows Forward FirstOnly zero Cut)
          (Timely two one two TwoRows Backward FirstOnly zero FirstOnly)))))
.

Lemma any_ok n p : anyIndex n p=true <-> exists j,j<n /\ p j=true.
Proof.
  induction n as [|n IH].
  - split;[discriminate|intros [i [l h]];lia].
  - cbn [anyIndex]. rewrite Bool.orb_true_iff,IH. split.
    + intros [[i [l h]]|h];[exists i|exists n];split;try assumption;lia.
    + intros [i [l h]]. destruct (Nat.eq_dec i n) as [->|ne];[right;assumption|].
      left. exists i. split;[lia|exact h].
Qed.

Lemma not_exists n p : anyIndex n p=false <-> forall i,i<n -> p i=false.
Proof.
  split.
  - intros no i hi. destruct (p i) eqn:y;[|reflexivity].
    assert (o:anyIndex n p=true) by (apply any_ok;exists i;split;assumption). congruence.
  - intro h. destruct (anyIndex n p) eqn:y;[|reflexivity].
    apply any_ok in y. destruct y as [j [l e]]. specialize (h j l). congruence.
Qed.

Theorem read_law : ReadLaw.
Proof.
  intros t d i a. unfold eqB,Reads,notB,lit. rewrite Bool.negb_true_iff,not_exists.
  split.
  - intros ok x hx u. specialize (ok x hx). unfold andB in ok.
    unfold eqB,lit in u. rewrite u in ok. unfold eqB,Support,lit,notB. now apply Bool.negb_true_iff.
  - intros ok x hx. destruct (a x) eqn:v;[|reflexivity].
    specialize (ok x hx v). unfold Support,notB,eqB,lit in ok. apply Bool.negb_true_iff in ok. exact ok.
Qed.

Lemma alternative t m d s i a : Other t m d s i a=true <->
    exists j,j<m /\ i<>j /\ s j=true /\ Accept t d j a.
Proof.
  unfold Other. rewrite any_ok. split.
  - intros [j [hj z]]. unfold andB,notB,sameN in z.
    repeat rewrite Bool.andb_true_iff in z.
    destruct z as [v [ne ok]]. apply Bool.negb_true_iff,Nat.eqb_neq in ne.
    exists j. exact (conj hj (conj ne (conj v (proj1 (read_law _ _ _ _) ok)))).
  - intros [j [hj [ne [v u]]]]. exists j. split;[exact hj|].
    unfold andB,notB,sameN. repeat rewrite Bool.andb_true_iff.
    split;[exact v|]. split;[apply Bool.negb_true_iff,Nat.eqb_neq;assumption|].
    exact (proj2 (read_law _ _ _ _) u).
Qed.

Lemma fitting t k a d i (l:size t a<=k) (ok:Accept t d i a) :
    exists b,b<Ways t k /\ Sub t a (Trim t k d i b).
Proof.
  destruct (spread_law t k a l) as [b [v u]]. exists b. split;[assumption|].
  intros x hx h. apply Bool.andb_true_iff. exact (conj (u x hx h) (ok x hx h)).
Qed.

Lemma extends_test t a b d i (u:Sub t a b) (p:Accept t d i b) : Accept t d i a.
Proof. intros x l h. exact (p x l (u x l h)). Qed.

Theorem lock_law : LockLaw.
Proof.
  intros t k m d s i. unfold eqB,lit,Lock. rewrite any_ok. split.
  - intros [b [hb alt]]. apply Bool.negb_true_iff in alt.
    exists (Trim t k d i b). split.
    + assert (sub:Sub t (Trim t k d i b) (card t k b)).
      { intros x hx u. exact (proj1 (proj1 (Bool.andb_true_iff _ _) u)). }
      pose proof (EveryQuote.monotone _ _ _ sub).
      pose proof (size_law _ _ _ hb) as v. unfold eqN,least in v. unfold leN. lia.
    + split.
      * intros x hx u. exact (proj2 (proj1 (Bool.andb_true_iff _ _) u)).
      * intros j hj ne p. unfold eqB,off. destruct (s j) eqn:a;[|reflexivity].
        assert (y:Other t m d s i (Trim t k d i b)=true).
        { apply alternative. exists j. exact (conj hj (conj ne (conj a p))). }
        congruence.
  - intros [a [l [p only]]]. destruct (fitting t k a d i l p) as [b [hb sub]].
    exists b. split;[assumption|]. apply Bool.negb_true_iff.
    destruct (Other t m d s i (Trim t k d i b)) eqn:e;[|reflexivity].
    apply alternative in e. destruct e as [j [hj [ne [v u]]]].
    specialize (only j hj ne (extends_test _ _ _ _ _ sub u)). unfold eqB,off in only. congruence.
Qed.

Theorem replacement_law : ReplacementLaw.
Proof.
  intros t k m d s i a no l p. destruct (fitting t k a d i l p) as [b [hb sub]].
  unfold Lock,eqB,off in no. rewrite not_exists in no. specialize (no b hb).
  apply Bool.negb_false_iff,alternative in no.
  destruct no as [j [hj [ne [v u]]]]. exists j.
  exact (conj hj (conj ne (conj v (extends_test _ _ _ _ _ sub u)))).
Qed.

Lemma stay t k m d r q i (diff:r i<>q) :
    Trace t k m d r (S q) i=Trace t k m d r q i.
Proof.
  unfold Trace. cbn [ticks]. unfold Step,sameN. rewrite (proj2 (Nat.eqb_neq _ _) diff). reflexivity.
Qed.

Lemma now t k m d r i :
    Trace t k m d r (S (r i)) i=Lock t k m d (Trace t k m d r (r i)) i.
Proof. unfold Trace. cbn [ticks]. unfold Step,sameN. rewrite Nat.eqb_refl. reflexivity. Qed.

Theorem pending_law : PendingLaw.
Proof.
  intros t k m d r q i h. unfold eqB,lit,leN in *.
  induction q as [|q IH];[reflexivity|]. rewrite stay by lia. apply IH. lia.
Qed.

Theorem fixed_law : FixedLaw.
Proof.
  intros t k m d r q i h. unfold ltN in h. unfold eqB.
  induction q as [|q IH];[lia|]. destruct (Nat.eq_dec (r i) q) as [e|ne].
  - subst q. apply now.
  - rewrite stay by assumption. apply IH. lia.
Qed.

Theorem stage_law : StageLaw.
Proof.
  intros t k m d r f q i final hi l.
  pose proof (final i hi) as v.
  unfold iffP,eqB,both,off,ltN,leN in *.
  destruct (Nat.lt_ge_cases (r i) q) as [h|h].
  - pose proof (fixed_law t k m d r q i h) as a.
    pose proof (fixed_law t k m d r m i ltac:(unfold ltN;lia)) as b.
    unfold eqB in a,b. rewrite a,<- b,v. tauto.
  - pose proof (pending_law t k m d r q i h) as u. unfold eqB,lit in u. rewrite u.
    split;[discriminate|intros [_ y];lia].
Qed.

Theorem carry_law : CarryLaw.
Proof.
  intros t k m d r q sep.
  induction q as [|q IH];intros a small yes.
  - destruct yes as [i [hi pass]]. exists i. split;[assumption|]. split;[reflexivity|assumption].
  - destruct (IH a small yes) as [i [hi [h p]]].
    destruct (Nat.eq_dec (r i) q) as [e|e].
    + subst q. destruct (Lock t k m d (Trace t k m d r (r i)) i) eqn:u.
      * exists i. split;[assumption|]. split;[unfold eqB;rewrite now;exact u|exact p].
      * destruct (replacement_law _ _ _ _ _ _ _ u small p) as [j [hj [diff [v b]]]].
        assert (ne:r j<>r i) by (intro y;apply diff;exact (sep i j hi hj (eq_sym y))).
        exists j. split;[assumption|]. split;[unfold eqB;rewrite stay by assumption;exact v|exact b].
    + exists i. split;[assumption|]. split;[unfold eqB;rewrite stay by assumption;exact h|exact p].
Qed.

Lemma necessity t k m d r f (ord:Order m r) (out:Ends t k m d r f) :
    Receipt t k m d r f.
Proof.
  destruct ord as [ran sep]. split.
  - intros a l h. destruct (carry_law t k m d r m sep a l h) as [i [u [p b]]].
    exists i. exact (conj u (conj (eq_trans (eq_sym (out i u)) p) b)).
  - intros i hi retain. pose proof (ran i hi) as li.
    assert (act:Lock t k m d (Trace t k m d r (r i)) i=true).
    { exact (eq_trans (eq_sym (fixed_law t k m d r m i li)) (eq_trans (out i hi) retain)). }
    destruct (proj1 (lock_law _ _ _ _ _ _) act) as [a [l [ok only]]].
    assert (when_j:forall j,j<m -> i<>j -> Accept t d j a -> f j=false /\ r j<r i).
    { intros j hj ne pass. apply (proj1 (stage_law t k m d r f (r i) j out hj (Nat.lt_le_incl _ _ li))).
      exact (only j hj ne pass). }
    exists a. split.
    + split;[exact l|]. split;[exact ok|]. intros j hj ne u. exact (proj1 (when_j j hj ne u)).
    + intros j hj ne u. exact (proj2 (when_j j hj ne u)).
Qed.

Lemma prefix_agrees t k m d r f (receipt:Receipt t k m d r f) q :
    forall i,i<m -> r i<q -> Trace t k m d r q i=f i.
Proof.
  induction q as [|q IH];intros i hi l;[lia|].
  destruct (Nat.eq_dec (r i) q) as [e|e].
  - subst q. rewrite now. destruct (f i) eqn:v.
    + destruct (proj2 receipt i hi v) as [a [[u [ok only]] early]].
      apply (proj2 (lock_law _ _ _ _ _ _)). exists a.
      split;[exact u|]. split;[exact ok|]. intros j hj ne b.
      exact (eq_trans (IH j hj (early j hj ne b)) (only j hj ne b)).
    + destruct (Lock t k m d (Trace t k m d r (r i)) i) eqn:z;[|reflexivity].
      destruct (proj1 (lock_law _ _ _ _ _ _) z) as [a [u [ok only]]].
      destruct (proj1 receipt a u (ex_intro _ i (conj hi ok))) as [j [hj [ret p]]].
      unfold eqB,lit in ret. assert (ne:i<>j) by (intro h;subst j;congruence).
      specialize (only j hj ne p). unfold eqB,off in only.
      destruct (Nat.lt_ge_cases (r j) (r i)) as [earlier|later].
      * rewrite (IH j hj earlier) in only. congruence.
      * pose proof (pending_law t k m d r (r i) j later) as on. unfold eqB,lit in on. congruence.
  - rewrite stay by assumption. apply IH;lia.
Qed.

Theorem receipt_law : ReceiptLaw.
Proof.
  intros t k m d r f ord. split;[apply necessity;assumption|].
  intros cert i hi. exact (prefix_agrees t k m d r f cert m i hi (proj1 ord i hi)).
Qed.

Theorem unique_law : UniqueLaw.
Proof.
  intros t k m d r f s ord a b i hi.
  exact (eq_trans (eq_sym (proj2 (receipt_law _ _ _ _ _ _ ord) a i hi))
    (proj2 (receipt_law _ _ _ _ _ _ ord) b i hi)).
Qed.

Theorem relax_law : RelaxLaw.
Proof.
  intros t k m d r f u ord other less h.
  destruct (proj1 (receipt_law _ _ _ _ _ _ ord) h) as [cover why].
  apply (proj2 (receipt_law _ _ _ _ _ _ other)).
  split;[exact cover|]. intros i hi yes. destruct (why i hi yes) as [a [x y]].
  exists a. split;[exact x|]. intros j hj ne pass.
  exact (less i j hi hj yes (proj2 (proj2 x) j hj ne pass) (y j hj ne pass)).
Qed.

Lemma count_bound f i : size i f<=i.
Proof.
  induction i as [|i IH];[reflexivity|]. cbn [size]. destruct (f i);lia.
Qed.

Lemma interval f i j (l:i<=j) : size i f<=size j f /\ size j f-size i f<=j-i.
Proof.
  induction j as [|j IH].
  - assert (i=0) by lia. subst i. lia.
  - destruct (Nat.eq_dec i (S j)) as [->|ne];[lia|].
    specialize (IH ltac:(lia)). cbn [size]. destruct (f j);lia.
Qed.

Lemma cut m i f (hi:i<m) : Sweep m f i<m /\
  (f i=true -> m-size m f<=Sweep m f i) /\
  (f i=false -> Sweep m f i<m-size m f).
Proof.
  pose proof (count_bound f i). pose proof (count_bound f m).
  pose proof (interval f (S i) m hi) as h. cbn [size] in h.
  unfold Sweep,choose,minus,successor. destruct (f i);simpl;intuition lia.
Qed.

Lemma later m i j f (l:i<j) (hj:j<m) : Sweep m f i<>Sweep m f j.
Proof.
  pose proof (interval f (S i) j l) as h. cbn [size] in h.
  pose proof (count_bound f i). pose proof (count_bound f j).
  pose proof (cut m i f ltac:(lia)). pose proof (cut m j f hj).
  unfold Sweep,choose,minus,successor in *. destruct (f i),(f j);simpl in *;intuition lia.
Qed.

Theorem sweep_law : SweepLaw.
Proof.
  intros m f. split.
  - split.
    + intros i hi. exact (proj1 (cut m i f hi)).
    + intros i j hi hj eq. destruct (Nat.lt_trichotomy i j) as [l|[e|l]].
      * exfalso. exact (later m i j f l hj eq).
      * exact e.
      * exfalso. exact (later m j i f l hi (eq_sym eq)).
  - intros r i j hi hj yes no _l.
    exact (Nat.lt_le_trans _ _ _ (proj2 (proj2 (cut m j f hj)) no)
      (proj1 (proj2 (cut m i f hi)) yes)).
Qed.

Theorem canonical_law : CanonicalLaw.
Proof.
  intros t k m d f. pose proof (receipt_law t k m d (Sweep m f) f (proj1 (sweep_law m f))) as rec.
  split.
  - intros [cover only]. apply (proj2 rec). split;[assumption|].
    intros i hi yes. destruct (only i hi yes) as [a p]. exists a. split;[assumption|].
    intros j hj ne pass.
    exact (Nat.lt_le_trans _ _ _ (proj2 (proj2 (cut m j f hj)) (proj2 (proj2 p) j hj ne pass))
      (proj1 (proj2 (cut m i f hi)) yes)).
  - intro out. destruct (proj1 rec out) as [cover act]. split;[assumption|].
    intros i hi yes. destruct (act i hi yes) as [a [p _]]. exists a. exact p.
Qed.

Theorem reach_law : ReachLaw.
Proof.
  intros t k m d f. split.
  - intro a. exists (Sweep m f).
    exact (conj (proj1 (sweep_law m f)) (proj1 (canonical_law _ _ _ _ _) a)).
  - intros [r [ord p]]. apply (proj2 (canonical_law _ _ _ _ _)).
    exact (relax_law _ _ _ _ _ _ _ ord (proj1 (sweep_law m f)) (proj2 (sweep_law m f) r) p).
Qed.

Theorem tie_law : TieLaw.
Proof.
  split;[intros i hi;apply Nat.lt_0_succ|].
  intro ok.
  assert (h:HitList zero two Generalist (fun _ => false)).
  { exists 0. split;[apply Nat.lt_0_succ|]. intros x hx p. reflexivity. }
  destruct (ok _ (Nat.le_refl 0) h) as [i [hi [yes _]]].
  unfold ltN,two in hi. destruct i as [|[|i]];[discriminate|discriminate|lia].
Qed.
Theorem compact_law : CompactLaw.
Proof.
  intros t k m d r f. split.
  - intros [cover early]. split;[exact cover|]. intros i hi kept.
    destruct (early i hi kept) as [a [[l [p u]] prior]].
    destruct (fitting t k a d i l p) as [b [hb sub]].
    assert (fits:size t (Trim t k d i b)<=k).
    { assert (left:Sub t (Trim t k d i b) (card t k b)).
      { intros x hx h. exact (proj1 (proj1 (Bool.andb_true_iff _ _) h)). }
      pose proof (EveryQuote.monotone _ _ _ left).
      pose proof (size_law t k b hb) as v. unfold eqN,least in v. lia. }
    exists b. split;[exact hb|]. split.
    + split;[assumption|]. split.
      * intros x hx h. exact (proj2 (proj1 (Bool.andb_true_iff _ _) h)).
      * intros j hj ne ok. exact (u j hj ne (extends_test _ _ _ _ _ sub ok)).
    + intros j hj ne ok. exact (prior j hj ne (extends_test _ _ _ _ _ sub ok)).
  - intros [cover idx]. split;[assumption|]. intros i hi kept.
    destruct (idx i hi kept) as [b [_ h]]. exists (Trim t k d i b). exact h.
Qed.

Lemma compete_plate : Accept two TwoRows one FirstOnly.
Proof.
  intros x hx p. unfold FirstOnly,sameN,eqB,lit in p.
  apply Nat.eqb_eq in p. subst x. reflexivity.
Qed.

Lemma other_row j (hj:ltN j two) (ne:neN zero j) : j=1.
Proof. unfold ltN,two,neN,zero in *. lia. Qed.

Lemma impossible_cut j (hj:ltN j two) (ne:neN zero j) (p:Accept two TwoRows j Cut) : False.
Proof. rewrite (other_row j hj ne) in p. specialize (p 1 (Nat.lt_succ_diag_r 1) eq_refl). discriminate. Qed.

Theorem plate_law : PlateLaw.
Proof.
  assert (old:Alone two one two TwoRows FirstOnly zero FirstOnly).
  { split;[exact (Nat.le_refl 1)|]. split;[intros x hx u;reflexivity|].
    intros j hj ne another. rewrite (other_row j hj ne). reflexivity. }
  split.
  - intros i hi. unfold ltN,two in hi. destruct i as [|[|i]];[reflexivity|reflexivity|lia].
  - split.
    + intros i hi. unfold ltN,two in hi. destruct i as [|[|i]];[reflexivity|reflexivity|lia].
    + split;[exact old|]. split.
      * intros [_ h]. exact (Nat.nlt_0_r 1 (h 1 (Nat.lt_succ_diag_r 1) ltac:(unfold neN,zero;lia) compete_plate)).
      * split.
        -- split.
           ++ split;[exact (Nat.le_refl 1)|]. split;[intros x hx u;reflexivity|].
              intros j hj ne p. exfalso. exact (impossible_cut j hj ne p).
           ++ intros j hj ne p. exfalso. exact (impossible_cut j hj ne p).
        -- split;[exact old|]. intros j hj ne p. rewrite (other_row j hj ne). exact (Nat.lt_0_succ 0).
Qed.
