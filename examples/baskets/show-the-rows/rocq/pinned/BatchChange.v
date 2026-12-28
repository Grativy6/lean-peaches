From Stdlib Require Import Arith Bool Lia.
Require Import RunNames LineItems EveryQuote DecisionTime AllPairs BeforeGroups OmissionClock RuleBook SameScore Overcount EditPrice.

Definition AllOn : Mark :=
fun _ => lit
.

Definition OneLine : nat -> Mark :=
fun i j => sameN j i
.

Definition Failed : nat -> Menu -> Mark -> Mark :=
fun m d u i => FitsInside m (d i) u
.

Definition PairIn : nat -> Mark -> nat -> nat -> Prop :=
fun k t i j => both (ltN i k) (both (ltN j k) (both (neN i j)
    (both (eqB (t i) lit) (eqB (t j) lit))))
.

Definition HasPair : nat -> Mark -> Prop :=
fun k t => someN (fun i => someN (fun j => PairIn k t i j))
.

Definition Twice : nat -> Mark -> bool :=
fun k t => anyIndex k (fun i => andB (t i)
  (anyIndex k (fun j => andB (notB (sameN i j)) (t j))))
.

Definition Passed : nat -> nat -> Menu -> Mark -> Mark -> Prop :=
fun k m d t u => EveryQuote.Sub k (Failed m d u) t
.

Definition Opened : nat -> Mark -> Mark -> bool :=
fun k t f => andB (FitsInside k f t) (anyIndex k f)
.

Definition Beyond : nat -> Mark -> Mark -> bool :=
fun k t f => andB (FitsInside k f t) (Twice k f)
.

Definition Interaction : nat -> nat -> Menu -> Mark -> Prop :=
fun k m d t => someRead (fun u => both (Passed k m d t u) (HasPair k (Failed m d u)))
.

Definition Joins : Menu -> nat -> nat -> Mark :=
fun d i j x => orB (d i x) (d j x)
.

Definition Together : nat -> Menu -> Mark -> Mark :=
fun k d t x => anyIndex k (fun i => andB (t i) (d i x))
.

Definition PairTest : nat -> nat -> Menu -> Mark -> Prop :=
fun k m d t => someN (fun i => someN (fun j => both (PairIn k t i j)
    (Passed k m d t (Joins d i j))))
.

Definition Proper : nat -> Mark -> Mark -> Prop :=
fun k a t => both (EveryQuote.Sub k a t) (deny (EveryQuote.Sub k t a))
.

Definition First : nat -> nat -> Menu -> Mark -> Prop :=
fun k m d t => both (Interaction k m d t)
   (eachMark (fun a => implies (Proper k a t) (deny (Interaction k m d a))))
.

Definition Forces : nat -> nat -> Menu -> Mark -> Prop :=
fun k m d t => allN (fun i => allN (fun j => implies (PairIn k t i j)
    (EveryQuote.Sub m (Together k d t) (Joins d i j))))
.

Definition Pattern : nat -> nat -> Menu -> Mark -> Prop :=
fun k m d t => both (HasPair k t)
   (both (Passed k m d t (Together k d t)) (Forces k m d t))
.

Definition Gain : nat -> nat -> Menu -> Mark -> Pay :=
fun k m d t e => PayIf (Opened k t (Failed m d (Opposite e)))
.

Definition Excess : nat -> nat -> Menu -> Mark -> Pay :=
fun k m d t e => PayIf (Beyond k t (Failed m d (Opposite e)))
.

Definition Batch : nat -> nat -> Menu -> Mark -> nat :=
fun k m d t => Tally m (Gain k m d t)
.

Definition SeparateCost : nat -> nat -> Menu -> Mark -> nat :=
fun k m d t => sumN k (fun i => choose (t i) (Batch k m d (OneLine i)) zero)
.

Definition ExtraCost : nat -> nat -> Menu -> Mark -> nat :=
fun k m d t => Tally m (Excess k m d t)
.

Definition Additive : nat -> nat -> Menu -> Mark -> Prop :=
fun k m d t => eqN (Batch k m d t) (SeparateCost k m d t)
.

Definition Irredundant : nat -> nat -> Menu -> Prop :=
fun k m d => allN (fun i => allN (fun j => implies (ltN i k) (implies (ltN j k)
   (implies (EveryQuote.Sub m (d i) (d j)) (eqN i j)))))
.

Definition AllExcept : Menu :=
fun i j => notB (sameN i j)
.

Definition Possible : nat -> nat -> Prop :=
fun k m => someMenu (fun d => both (Irredundant k m d) (First k m d AllOn))
.

Definition Closure : nat -> nat -> Menu -> nat -> nat -> Mark :=
fun k m d i j x => andB (lower x k) (Failed m d (Joins d i j) x)
.

Definition Candidate : nat -> nat -> Menu -> Mark -> Prop :=
fun k m d t => someN (fun i => someN (fun j => both (PairIn k AllOn i j)
   (EqualOn k (Closure k m d i j) t)))
.

Definition FailLaw : Prop :=
allN (fun m => allMenu (fun d => eachMark (fun u => allN (fun i =>
  iffP (eqB (Failed m d u i) lit) (EveryQuote.Sub m (d i) u)))))
.

Definition PairLaw : Prop :=
allN (fun k => eachMark (fun t =>
  iffP (eqB (Twice k t) lit) (HasPair k t)))
.

Definition GainLaw : Prop :=
allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun t => eachMark (fun u =>
  iffP (eqB (Opened k t (Failed m d u)) lit)
    (both (Passed k m d t u) (deny (Passed k m d (fun _ => off) u))))))))
.

Definition MissedLaw : Prop :=
allN (fun k => eachMark (fun t => eachMark (fun f =>
  iffP (eqB (Beyond k t f) lit)
    (both (eqB (Opened k t f) lit)
     (allN (fun i => implies (ltN i k) (eqB (Opened k (OneLine i) f) off)))))))
.

Definition PairTestLaw : Prop :=
allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun t =>
  iffP (Interaction k m d t) (PairTest k m d t)))))
.

Definition AllFailLaw : Prop :=
allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun t => eachMark (fun u =>
  implies (First k m d t) (implies (Passed k m d t u)
    (implies (HasPair k (Failed m d u)) (EqualOn k (Failed m d u) t))))))))
.

Definition FirstLaw : Prop :=
allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun t =>
  iffP (First k m d t) (Pattern k m d t)))))
.

Definition SheetLaw : Prop :=
allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun t => eachMark (fun u =>
  implies (First k m d t)
    (iffP (eqB (Beyond k t (Failed m d u)) lit)
      (both (Passed k m d t u) (EveryQuote.Sub m (Together k d t) u))))))))
.

Definition LedgerLaw : Prop :=
allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun t =>
  eqN (Batch k m d t) (addN (SeparateCost k m d t) (ExtraCost k m d t))))))
.

Definition WeightLaw : Prop :=
allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun t =>
  both (eqN (Batch k m d t) (Weighted m (Gain k m d t)))
    (eqN (ExtraCost k m d t) (Weighted m (Excess k m d t)))))))
.

Definition StrictLaw : Prop :=
allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun t =>
  iffP (ltN (SeparateCost k m d t) (Batch k m d t)) (Interaction k m d t)))))
.

Definition AddLaw : Prop :=
allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun t =>
  iffP (Additive k m d t) (deny (PairTest k m d t))))))
.

Definition BatchLaw : Prop :=
allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun t =>
  iffP (First k m d t)
    (both (ltN (SeparateCost k m d t) (Batch k m d t))
     (eachMark (fun a => implies (Proper k a t) (Additive k m d a))))))))
.

Definition SharpLaw : Prop :=
allN (fun k => allN (fun m =>
  implies (leN two k) (implies (leN k m)
    (both (Irredundant k m AllExcept) (First k m AllExcept AllOn)))))
.

Definition LimitLaw : Prop :=
allN (fun k => allN (fun m =>
  iffP (Possible k m) (both (leN two k) (leN k m))))
.

Definition TriangleLaw : Prop :=
both (eqN (SeparateCost three three AllExcept AllOn) six)
    (both (eqN (ExtraCost three three AllExcept AllOn) six)
      (eqN (Batch three three AllExcept AllOn) (addN six six)))
.

Definition SeventeenLaw : Prop :=
both (Possible seventeen seventeen) (deny (Possible seventeen (minus seventeen one)))
.

Definition FloorLaw : Prop :=
allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun t => eachMark (fun u =>
  implies (eqB (Beyond k t (Failed m d u)) lit)
    (leN (Weight m (Opposite u)) (ExtraCost k m d t)))))))
.

Definition CrownLaw : Prop :=
allN (fun k => allN (fun m =>
  implies (leN two k) (eqN (ExtraCost k m AllExcept AllOn) (Fact m))))
.

Definition ReachLaw : Prop :=
allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun t =>
  iffP (Interaction k m d t)
    (someRead (fun a => both (Candidate k m d a) (EveryQuote.Sub k a t)))))))
.

Definition MinimalLaw : Prop :=
allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun t =>
  iffP (First k m d t)
    (both (Candidate k m d t)
      (eachMark (fun a => implies (Proper k a t) (deny (Candidate k m d a)))))))))
.

Theorem fail_law : FailLaw.
Proof. exact (fun m d u i => SameScore.inside_law m (d i) u). Qed.

Theorem pair_law : PairLaw.
Proof.
  intros k t. unfold Twice,iffP,eqB,lit,andB,notB,sameN.
  rewrite DecisionTime.any_ok. split.
  - intros [i [l h]]. apply Bool.andb_true_iff in h. destruct h as [a b].
    apply DecisionTime.any_ok in b. destruct b as [j [g z]]. apply Bool.andb_true_iff in z.
    destruct z as [q v]. apply Bool.negb_true_iff in q. apply Nat.eqb_neq in q.
    exists i,j. repeat split;assumption.
  - intros [i [j [l [g [h [a b]]]]]]. exists i. split;[assumption|]. apply Bool.andb_true_iff.
    split;[assumption|]. apply DecisionTime.any_ok. exists j. split;[assumption|].
    apply Bool.andb_true_iff. split;[apply Bool.negb_true_iff;apply Nat.eqb_neq|];assumption.
Qed.

Lemma on_bit k t f :
    Opened k t f=true <-> EveryQuote.Sub k f t /\ exists i,i<k /\ f i=true.
Proof.
  unfold Opened,andB. rewrite Bool.andb_true_iff,DecisionTime.any_ok.
  split;intros [h e];split;try exact e;apply inside_law;assumption.
Qed.

Lemma more k t f :
    Beyond k t f=true <-> EveryQuote.Sub k f t /\ HasPair k f.
Proof.
  unfold Beyond,andB. rewrite Bool.andb_true_iff.
  split;intros [h e];split;[apply inside_law|apply pair_law|apply inside_law|apply pair_law];assumption.
Qed.

Theorem gain_law : GainLaw.
Proof.
  intros k m d t u. split.
  - intro e. destruct (proj1 (on_bit _ _ _) e) as [p [i [l z]]].
    split;[exact p|]. intro h. exact (Bool.diff_false_true (h i l z)).
  - intros [p n]. apply on_bit. split;[exact p|].
    destruct (anyIndex k (Failed m d u)) eqn:h;[apply DecisionTime.any_ok;assumption|].
    exfalso. apply n. intros i l z.
    pose proof (proj2 (DecisionTime.any_ok _ _) (ex_intro _ i (conj l z))) as yes.
    rewrite h in yes. discriminate.
Qed.

Lemma one_yes i j : OneLine i j=true <-> j=i.
Proof. apply Nat.eqb_eq. Qed.

Lemma lone k (f:Mark) i (l:i<k) (z:f i=true) (q:~HasPair k f) : Opened k (OneLine i) f=true.
Proof.
  apply on_bit. split;[|exists i;auto].
  intros j h p. apply one_yes.
  destruct (Nat.eq_dec j i) as [e|e];[exact e|].
  exfalso. apply q. exists j,i. repeat split;assumption.
Qed.

Theorem missed_law : MissedLaw.
Proof.
  intros k t f. split.
  - intro e. destruct (proj1 (more _ _ _) e) as [p [i [j [l [g [h [a b]]]]]]].
    split;[apply on_bit;split;[exact p|exists i;auto]|].
    intros x _. change (Opened k (OneLine x) f=false).
    destruct (Opened k (OneLine x) f) eqn:v;[|reflexivity].
    pose proof (proj1 (proj1 (on_bit _ _ _) v)) as s.
    exfalso. apply h. exact (eq_trans (proj1 (one_yes _ _) (s i l a)) (eq_sym (proj1 (one_yes _ _) (s j g b)))).
  - intros [e no]. destruct (proj1 (on_bit _ _ _) e) as [p [i [l z]]].
    apply more. split;[exact p|].
    destruct (Twice k f) eqn:v;[apply pair_law;assumption|]. exfalso.
    assert (h:~HasPair k f).
    { intro bad. pose proof (proj2 (pair_law _ _) bad). unfold eqB,lit in *. congruence. }
    exact (Bool.diff_false_true (eq_trans (eq_sym (no i l)) (lone k _ _ l z h))).
Qed.

Lemma lift_pair k f t i j (s:EveryQuote.Sub k f t) (p:PairIn k f i j) : PairIn k t i j.
Proof.
  destruct p as [l [g [h [a b]]]]. repeat split;try assumption;apply s;assumption.
Qed.

Lemma prefix_pass k m d t u v (s:EveryQuote.Sub m v u) (p:Passed k m d t u) : Passed k m d t v.
Proof.
  intros i l z. apply p;[exact l|]. apply fail_law. intros x h a.
  exact (s x h (proj1 (fail_law _ _ _ _) z x h a)).
Qed.

Lemma join_le k m d u i j (p:PairIn k (Failed m d u) i j) : EveryQuote.Sub m (Joins d i j) u.
Proof.
  destruct p as [_ [_ [_ [left right]]]].
  intros x h y. destruct (proj1 (Bool.orb_true_iff _ _) y) as [a|a].
  - exact (proj1 (fail_law _ _ _ _) left x h a).
  - exact (proj1 (fail_law _ _ _ _) right x h a).
Qed.

Lemma join_fails k m d i j t (p:PairIn k t i j) : PairIn k (Failed m d (Joins d i j)) i j.
Proof.
  destruct p as [l [g [h _]]]. repeat split;try assumption;apply fail_law;intros x l' z;
    apply Bool.orb_true_iff;auto.
Qed.

Theorem pair_test_law : PairTestLaw.
Proof.
  intros k m d t. split.
  - intros [u [p [i [j h]]]]. exists i,j. split.
    + exact (lift_pair _ _ _ _ _ p h).
    + exact (prefix_pass _ _ _ _ _ _ (join_le _ _ _ _ _ _ h) p).
  - intros [i [j [h p]]]. exists (Joins d i j). split;[exact p|].
    exists i,j. exact (join_fails _ _ _ _ _ _ h).
Qed.

Lemma all_back k m d t u (first:First k m d t) (p:Passed k m d t u) (pair:HasPair k (Failed m d u)) :
    EveryQuote.Sub k t (Failed m d u).
Proof.
  destruct (FitsInside k t (Failed m d u)) eqn:e;[apply inside_law;assumption|].
  exfalso. apply (proj2 first (Failed m d u)).
  - split;[exact p|]. intro h. exact (Bool.diff_false_true (eq_trans (eq_sym e) (proj2 (inside_law _ _ _) h))).
  - exists u. split;[intros i l z;exact z|exact pair].
Qed.

Theorem all_fail_law : AllFailLaw.
Proof.
  intros k m d t u first p pair i l.
  pose proof (all_back k m d t u first p pair i l) as back. specialize (p i l).
  unfold implies,eqB,lit in *. destruct (Failed m d u i),(t i);intuition congruence.
Qed.

Lemma together_iff k d t x :
    Together k d t x=true <-> exists i,i<k /\ t i=true /\ d i x=true.
Proof.
  unfold Together,andB. rewrite DecisionTime.any_ok.
  split;intros [i [l h]];exists i;split;try assumption;apply Bool.andb_true_iff;assumption.
Qed.

Lemma merge_fails k d t m u :
    EveryQuote.Sub m (Together k d t) u <-> EveryQuote.Sub k t (Failed m d u).
Proof.
  split.
  - intros h i l z. apply fail_law. intros x g e. apply h;[exact g|].
    apply together_iff. exists i. auto.
  - intros h x g e. destruct (proj1 (together_iff _ _ _ _) e) as [i [l [z v]]].
    exact (proj1 (fail_law _ _ _ _) (h i l z) x g v).
Qed.

Lemma join_small k d t i j m (p:PairIn k t i j) : EveryQuote.Sub m (Joins d i j) (Together k d t).
Proof.
  destruct p as [l [g [_ [a b]]]]. intros x _ z. apply together_iff.
  destruct (proj1 (Bool.orb_true_iff _ _) z) as [e|e];[exists i|exists j];auto.
Qed.

Theorem first_law : FirstLaw.
Proof.
  intros k m d t. split.
  - intro h. destruct (proj1 h) as [u [p f]].
    pose proof (proj2 (merge_fails _ _ _ _ _) (all_back _ _ _ _ _ h p f)) as inc.
    pose proof (prefix_pass _ _ _ _ _ _ inc p) as base. split.
    + destruct f as [i [j a]]. exists i,j. exact (lift_pair _ _ _ _ _ p a).
    + split;[exact base|]. intros i j pair. apply merge_fails.
      apply (all_back _ _ _ _ _ h).
      * exact (prefix_pass _ _ _ _ _ _ (join_small _ _ _ _ _ _ pair) base).
      * exists i,j. exact (join_fails _ _ _ _ _ _ pair).
  - intros [[i [j pair]] [base forces]]. split.
    + apply pair_test_law. exists i,j. split;[assumption|].
      exact (prefix_pass _ _ _ _ _ _ (join_small _ _ _ _ _ _ pair) base).
    + intros a [sub less] [u [p [b [c h]]]].
      pose proof (forces b c (lift_pair _ _ _ _ _ sub (lift_pair _ _ _ _ _ p h))) as z.
      assert (all:EveryQuote.Sub m (Together k d t) u).
      { intros x g y. exact (join_le _ _ _ _ _ _ h x g (z x g y)). }
      apply less. intros r l v. exact (p r l (proj1 (merge_fails _ _ _ _ _) all r l v)).
Qed.

Theorem sheet_law : SheetLaw.
Proof.
  intros k m d t u h. split.
  - intro yes. destruct (proj1 (more _ _ _) yes) as [p f].
    split;[exact p|]. apply merge_fails. exact (all_back _ _ _ _ _ h p f).
  - intros [p v]. destruct (proj1 (proj1 (first_law _ _ _ _) h)) as [i [j q]].
    apply more. split;[exact p|]. exists i,j.
    exact (lift_pair _ _ _ _ _ (proj1 (merge_fails _ _ _ _ _) v) q).
Qed.

Lemma total_zero k (f:View) (h:forall i,i<k -> f i=0) : sumN k f=0.
Proof.
  induction k as [|k ih];[reflexivity|]. cbn [sumN].
  rewrite ih, (h k);[reflexivity|lia|intros i l;apply h;lia].
Qed.

Lemma total_one k i (f:View) (l:i<k) (v:f i=1)
    (h:forall j,j<k -> j<>i -> f j=0) : sumN k f=1.
Proof.
  induction k as [|k ih];[lia|]. cbn [sumN].
  destruct (Nat.eq_dec k i) as [e|e].
  - subst i. rewrite (total_zero k f),v;[reflexivity|intros;apply h;lia].
  - rewrite ih,(h k);try lia. intros. apply h;lia.
Qed.

Lemma unit_at k t f :
    PayIf (Opened k t f)=
     sumN k (fun i => choose (t i) (PayIf (Opened k (OneLine i) f)) zero) + PayIf (Beyond k t f).
Proof.
  destruct (Opened k t f) eqn:a.
  - destruct (proj1 (on_bit k t f) a) as [p [i [l h]]].
    destruct (Beyond k t f) eqn:b.
    + rewrite total_zero;[reflexivity|]. intros j g.
      pose proof (proj2 (proj1 (missed_law k t f) b) j g) as e.
      change (Opened k (OneLine j) f=false) in e. rewrite e. destruct (t j);reflexivity.
    + assert (q:~HasPair k f).
      { intro y. exact (Bool.diff_false_true (eq_trans (eq_sym b) (proj2 (more _ _ _) (conj p y)))). }
      rewrite (total_one k i);[reflexivity|assumption| |].
      * assert (yes:t i=true) by exact (p i l h).
        rewrite yes,(lone _ _ _ l h q). reflexivity.
      * intros j g ne. destruct (Opened k (OneLine j) f) eqn:e;[|destruct (t j);reflexivity].
        exfalso. apply ne. symmetry. apply one_yes. exact (proj1 (proj1 (on_bit _ _ _) e) i l h).
  - destruct (Beyond k t f) eqn:b.
    + exact (False_rect _ (Bool.diff_false_true (eq_trans (eq_sym a) (proj1 (proj1 (missed_law k t f) b))))).
    + rewrite total_zero;[reflexivity|]. intros i l. destruct (t i) eqn:z;[|reflexivity].
      destruct (Opened k (OneLine i) f) eqn:e;[|reflexivity].
      destruct (proj1 (on_bit _ _ _) e) as [p h].
      assert (bad:Opened k t f=true).
      { apply on_bit. split;[|assumption]. intros j g y.
        pose proof (proj1 (one_yes _ _) (p j g y)). subst j. exact z. }
      congruence.
Qed.

Lemma sum_eq n (f g:View) (h:forall i,f i=g i) : sumN n f=sumN n g.
Proof. induction n as [|n ih];[reflexivity|]. cbn [sumN]. rewrite ih,h. reflexivity. Qed.

Lemma sum_add n (f g:View) :
    sumN n (fun i => f i+g i)=sumN n f+sumN n g.
Proof. induction n as [|n ih];[reflexivity|]. cbn [sumN]. rewrite ih. lia. Qed.

Lemma swap n k (f:nat -> View) :
    sumN n (fun z => sumN k (f z))=sumN k (fun i => sumN n (fun z => f z i)).
Proof.
  induction k as [|k ih].
  - apply total_zero. intros. reflexivity.
  - cbn [sumN]. rewrite sum_add,ih. reflexivity.
Qed.

Theorem ledger_law : LedgerLaw.
Proof.
  intros k m d t.
  pose (r:=fun z => Failed m d (Opposite (Early (Schedule m z)))).
  pose (f:=fun z i => choose (t i) (PayIf (Opened k (OneLine i) (r z))) zero).
  pose (n:=Fact (successor m)).
  change (sumN n (fun z => PayIf (Opened k t (r z))) =
    sumN k (fun i => choose (t i) (sumN n (fun z => PayIf (Opened k (OneLine i) (r z)))) zero)
     + sumN n (fun z => PayIf (Beyond k t (r z)))).
  rewrite (sum_eq n _ _ (fun z => unit_at k t (r z))),sum_add. f_equal. refine (eq_trans (swap n k f) _). apply sum_eq. intro i. unfold f. destruct (t i);[reflexivity|].
  apply total_zero. intros. reflexivity.
Qed.

Lemma any_ext n (f g:Mark) (e:forall i,i<n -> f i=g i) : anyIndex n f=anyIndex n g.
Proof.
  induction n as [|n ih];[reflexivity|]. cbn [anyIndex]. rewrite e,ih;[reflexivity|intros;apply e;lia|lia].
Qed.

Lemma failed_same m d u v (h:EqualOn m u v) i : Failed m d u i=Failed m d v i.
Proof.
  unfold Failed,FitsInside. f_equal. apply any_ext. intros x l.
  exact (f_equal (fun b => andB (d i x) (notB b)) (h x l)).
Qed.

Lemma beyond_same k t m d u v (h:EqualOn m u v) :
    Beyond k t (Failed m d u)=Beyond k t (Failed m d v).
Proof.
  unfold Beyond,FitsInside,Twice. f_equal.
  - f_equal. apply any_ext. intros i l. rewrite (failed_same _ _ _ _ h). reflexivity.
  - apply any_ext. intros i l. rewrite (failed_same _ _ _ _ h i). f_equal.
    apply any_ext. intros j g. rewrite (failed_same _ _ _ _ h j). reflexivity.
Qed.

Lemma local_excess k m d t : Scope m (Excess k m d t).
Proof.
  intros s u e. unfold eqN,Excess. f_equal. apply beyond_same. apply op_m. exact e.
Qed.

Theorem weight_law : WeightLaw.
Proof.
  intros k m d t. split;apply SameScore.weight_law;[|apply local_excess].
  intros s u e. unfold Gain,Opened,FitsInside,eqN. f_equal. f_equal.
  - f_equal. apply any_ext. intros i l. rewrite (failed_same _ _ _ _ (op_m m s u e) i). reflexivity.
  - apply any_ext. intros i l. apply failed_same. apply op_m. exact e.
Qed.

Lemma local_charge k m d t :
    Scope m (fun s => Weight m s * Excess k m d t s).
Proof.
  intros s u e. unfold eqN,Weight.
  rewrite (SameScore.size_ext m s u e),(local_excess k m d t s u e). reflexivity.
Qed.

Theorem floor_law : FloorLaw.
Proof.
  intros k m d t u h.
  pose proof (proj1 (EditPrice.point_law m _ (Opposite u) (local_charge k m d t))) as z.
  assert (p:Excess k m d t (Opposite u)=1).
  { unfold Excess. rewrite (beyond_same _ _ _ _ _ _ (opp m u)),h. reflexivity. }
  unfold leN in *. unfold ExtraCost. rewrite (proj2 (weight_law k m d t)).
  rewrite p,Nat.mul_1_r in z. exact z.
Qed.

Lemma sum_has n (f:View) (pos:0<sumN n f) : exists i,i<n /\ 0<f i.
Proof.
  induction n as [|n ih];[cbn in pos;lia|]. cbn [sumN] in pos.
  destruct (Nat.eq_dec (f n) 0) as [e|e].
  - destruct (ih ltac:(lia)) as [i [l z]]. exists i. split;lia.
  - exists n. split;lia.
Qed.

Theorem strict_law : StrictLaw.
Proof.
  intros k m d t. unfold iffP,ltN.
  pose proof (ledger_law k m d t) as e. unfold eqN,addN in e. rewrite e.
  split.
  - intro pos. assert (good:0<ExtraCost k m d t) by lia.
    unfold ExtraCost,Tally in good. destruct (sum_has _ _ good) as [z [_ h]].
    pose (u:=Opposite (Early (Schedule m z))).
    change (0<PayIf (Beyond k t (Failed m d u))) in h.
    destruct (Beyond k t (Failed m d u)) eqn:a;[|change (0<0) in h;lia].
    exists u. exact (proj1 (more _ _ _) a).
  - intros [u [p f]].
    pose proof (floor_law k m d t u (proj2 (more _ _ _) (conj p f))) as lo.
    pose proof (weight_pos m (Opposite u)) as hi. unfold leN in lo. lia.
Qed.

Theorem add_law : AddLaw.
Proof.
  intros k m d t.
  pose proof (ledger_law k m d t) as e. unfold eqN,addN in e.
  unfold Additive,iffP,eqN,deny. rewrite <-(pair_test_law k m d t),<-(strict_law k m d t).
  unfold ltN. lia.
Qed.

Theorem batch_law : BatchLaw.
Proof.
  intros k m d t. split.
  - intros [h no]. split;[apply strict_law;exact h|].
    intros a g. apply add_law. intro p. apply (no a g). apply pair_test_law. exact p.
  - intros [h ok]. split;[apply strict_law;exact h|].
    intros a g p. apply (proj1 (add_law k m d a) (ok a g)). apply pair_test_law. exact p.
Qed.

Lemma joined_all i j (e:i<>j) x : Joins AllExcept i j x=true.
Proof.
  unfold Joins,AllExcept,orB,notB,sameN. apply Bool.orb_true_iff.
  destruct (Nat.eq_dec i x) as [a|a].
  - right. apply Bool.negb_true_iff,Nat.eqb_neq. lia.
  - left. apply Bool.negb_true_iff,Nat.eqb_neq. assumption.
Qed.

Lemma extreme k m (twoK:2<=k) : First k m AllExcept AllOn.
Proof.
  apply first_law. split.
  - exists 0,1. unfold PairIn,both,ltN,neN,eqB,AllOn. repeat split;lia.
  - split;[intros i l y;reflexivity|].
    intros i j [_ [_ [e _]]] x _ _. exact (joined_all i j e x).
Qed.

Theorem sharp_law : SharpLaw.
Proof.
  intros k m twoK km. split;[|apply extreme;exact twoK].
  intros i j l g sub. destruct (Nat.eq_dec i j) as [e|e];[assumption|].
  assert (a:AllExcept i j=true) by (apply Bool.negb_true_iff,Nat.eqb_neq;assumption).
  pose proof (sub j (Nat.lt_le_trans _ _ _ g km) a) as h.
  change (negb (Nat.eqb j j)=true) in h. rewrite Nat.eqb_refl in h. discriminate.
Qed.

Lemma hole k m d (twoK:2<=k) (h:Irredundant k m d) i (l:i<k) :
    exists x,x<m /\ Together k d AllOn x=true /\ d i x=false.
Proof.
  assert (other:exists j,j<k /\ j<>i).
  { destruct (Nat.eq_dec i 0) as [e|e];[exists 1|exists 0];split;lia. }
  destruct other as [j [g ne]].
  assert (missing:anyIndex m (fun x => andB (d j x) (notB (d i x)))=true).
  { destruct (anyIndex m (fun x => andB (d j x) (notB (d i x)))) eqn:a;[reflexivity|].
    exfalso. apply ne. apply h;try assumption. apply inside_law.
    unfold FitsInside. rewrite a. reflexivity. }
  destruct (proj1 (DecisionTime.any_ok _ _) missing) as [x [b c]].
  destruct (proj1 (Bool.andb_true_iff _ _) c) as [yes no].
  exists x. split;[exact b|]. split;[|apply Bool.negb_true_iff;assumption].
  apply together_iff. exists j. split;[exact g|]. split;[reflexivity|exact yes].
Qed.

Theorem limit_law : LimitLaw.
Proof.
  intros k m. split.
  - intros [d [irr h]]. destruct (proj1 (first_law _ _ _ _) h) as [[p [q [l [g [e _]]]]] [_ force]].
    assert (a:2<=k) by (unfold ltN,neN in *;lia).
    destruct (LineItems.finite_choices k (fun i x => x<m /\ Together k d AllOn x=true /\ d i x=false)
       (hole k m d a irr)) as [w hw].
    split;[exact a|]. apply RunNames.capacity_law. exists w. split;[intros i v;exact (proj1 (hw i v))|].
    apply RunNames.label_law. intros i j u v same.
    destruct (Nat.eq_dec i j) as [y|y];[exact y|].
    destruct (hw i u) as [z [yes no]]. destruct (hw j v) as [_ [_ no2]].
    assert (pair:PairIn k AllOn i j) by (repeat split;assumption).
    pose proof (force i j pair (w i) z yes) as bad.
    unfold Joins in bad. rewrite no,same,no2 in bad. discriminate.
  - intros [a b]. exists AllExcept. exact (sharp_law k m a b).
Qed.

Theorem triangle_law : TriangleLaw.
Proof. vm_compute. repeat split. Qed.

Theorem seventeen_law : SeventeenLaw.
Proof.
  split;[apply limit_law;split;unfold leN,two,seventeen;lia|].
  intro p. pose proof (proj2 (proj1 (limit_law _ _) p)).
  unfold leN,seventeen,minus,one in *. lia.
Qed.

Theorem crown_law : CrownLaw.
Proof.
  intros k m twoK. change (2<=k) in twoK.
  assert (full:Beyond k AllOn (Failed m AllExcept AllOn)=true).
  { apply more. split;[intros i h _;reflexivity|].
    assert (z:forall i,Failed m AllExcept AllOn i=true).
    { intro i. apply fail_law. intros x h y. reflexivity. }
    exists 0,1. unfold PairIn,both,ltN,neN,eqB,lit. repeat split;try lia;apply z. }
  pose (e:=Opposite AllOn).
  assert (witness:Excess k m AllExcept AllOn e=1).
  { unfold e,Excess. rewrite (beyond_same _ _ _ _ _ _ (opp m AllOn)),full. reflexivity. }
  assert (mass:Weight m e=Fact m).
  { assert (z:size m e=0).
    { clear witness full. induction m as [|m ih];[reflexivity|].
      cbn [size]. rewrite ih. reflexivity. }
    unfold Weight,times,minus. rewrite z,Nat.sub_0_r. change (1*Fact m=Fact m). lia. }
  pose proof (proj2 (EditPrice.point_law m _ e (local_charge k m AllExcept AllOn))) as single.
  assert (value:ExtraCost k m AllExcept AllOn=Weighted m (Excess k m AllExcept AllOn))
    by exact (proj2 (weight_law _ _ _ _)).
  change (ExtraCost k m AllExcept AllOn=Fact m).
  rewrite value,<-mass,<- (Nat.mul_1_r (Weight m e)),<-witness.
  apply single. intros s pos x b.
  assert (y:Beyond k AllOn (Failed m AllExcept (Opposite s))=true).
  { destruct (Beyond k AllOn (Failed m AllExcept (Opposite s))) eqn:c;[reflexivity|].
    change (0<Weight m s*Excess k m AllExcept AllOn s) in pos.
    unfold Excess in pos. rewrite c in pos. change (0<Weight m s*0) in pos. lia. }
  destruct (proj1 (more _ _ _) y) as [_ [i [j p]]].
  apply Bool.negb_true_iff.
  exact (join_le _ _ _ _ _ _ p x b (joined_all i j (proj1 (proj2 (proj2 p))) x)).
Qed.

Lemma bound_bit k m d i j x (h:x<k) :
    Closure k m d i j x=Failed m d (Joins d i j) x.
Proof. unfold Closure,lower,andB. rewrite (proj2 (Nat.ltb_lt x k) h). reflexivity. Qed.

Theorem reach_law : ReachLaw.
Proof.
  intros k m d t. split.
  - intro e. destruct (proj1 (pair_test_law _ _ _ _) e) as [i [j [y p]]].
    exists (Closure k m d i j). split.
    + exists i,j. split;[destruct y as [l [g [h _]]];repeat split;assumption|intros x h;reflexivity].
    + intros x h a. apply p;[assumption|]. exact (eq_trans (eq_sym (bound_bit _ _ _ _ _ _ h)) a).
  - intros [a [[i [j [pair eq]]] sub]].
    exists (Joins d i j). split.
    + intros x h y. apply sub;[assumption|].
      exact (eq_trans (eq_sym (eq x h)) (eq_trans (bound_bit _ _ _ _ _ _ h) y)).
    + exists i,j. exact (join_fails _ _ _ _ _ _ pair).
Qed.

Theorem minimal_law : MinimalLaw.
Proof.
  intros k m d t. split.
  - intros [e no]. destruct (proj1 (reach_law _ _ _ _) e) as [a [c s]].
    assert (back:EveryQuote.Sub k t a).
    { destruct (FitsInside k t a) eqn:v;[apply inside_law;exact v|].
      exfalso. apply (no a).
      - split;[exact s|]. intro f. exact (Bool.diff_false_true (eq_trans (eq_sym v) (proj2 (inside_law _ _ _) f))).
      - apply reach_law. exists a. split;[exact c|intros x h y;exact y]. }
    split.
    + destruct c as [i [j [p v]]]. exists i,j. split;[assumption|].
      intros x h. refine (eq_trans (v x h) _).
      specialize (s x h). specialize (back x h). unfold implies,eqB,lit in *.
      destruct (a x),(t x);intuition congruence.
    + intros b small z. apply (no b small). apply reach_law. exists b.
      split;[assumption|intros x h y;assumption].
  - intros [z no]. split.
    + apply reach_law. exists t. split;[assumption|intros x h y;assumption].
    + intros a [s n] y. destruct (proj1 (reach_law _ _ _ _) y) as [b [u sub]].
      apply (no b);[|exact u]. split.
      * intros x l p. exact (s x l (sub x l p)).
      * intro v. apply n. intros x l p. exact (sub x l (v x l p)).
Qed.
