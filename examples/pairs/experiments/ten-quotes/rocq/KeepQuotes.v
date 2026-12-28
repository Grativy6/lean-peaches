From Stdlib Require Import Arith Bool Lia.
Require Import RunNames LineItems Shortest Withheld Redactions.

Definition Grouped : nat -> nat -> nat -> View -> Menu -> Prop :=
fun t h m g e => allN (fun i => allN (fun j => allN (fun x =>
  implies (ltN i m) (implies (ltN j m) (implies (eqN (g i) (g j))
    (implies (leN t x) (implies (ltN x (addN t h)) (eqB (e i x) (e j x)))))))))
.

Definition InScope : nat -> nat -> nat -> Menu -> View -> Menu -> Prop :=
fun t h m d g e => both (Agrees t m d e) (Grouped t h m g e)
.

Definition Serves : nat -> Menu -> View -> nat -> nat -> Prop :=
fun t d g i j => both (eqN (g i) (g j))
  (allN (fun x => implies (ltN x t) (implies (eqB (d i x) off) (eqB (d j x) off))))
.

Definition Has : nat -> nat -> nat -> Menu -> View -> Prop :=
fun u m k d w => someN (fun i => both (ltN i m) (FitsView u k d w i))
.

Definition Sound : nat -> nat -> nat -> Menu -> View -> nat -> View -> Prop :=
fun t h m d g r f => both (Fits r m f) (allMenu (fun e => implies (InScope t h m d g e)
  (allN (fun k => allMap (fun w => iffP (Has (addN t h) m k e w)
    (Has (addN t h) r k (Pull f e) w))))))
.

Definition Covers : nat -> nat -> Menu -> View -> nat -> View -> Prop :=
fun t m d g r f => allN (fun i => implies (ltN i m)
  (someN (fun j => both (ltN j r) (Serves t d g i (f j)))))
.

Definition Tight : nat -> Menu -> View -> nat -> View -> Prop :=
fun t d g r f => allN (fun a => allN (fun b =>
  implies (ltN a r) (implies (ltN b r)
    (implies (Serves t d g (f a) (f b)) (eqN a b)))))
.

Definition Smallest : nat -> nat -> nat -> Menu -> View -> nat -> View -> Prop :=
fun t h m d g r f => both (Sound t h m d g r f)
  (allN (fun s => allMap (fun p => implies (Sound t h m d g s p) (leN r s))))
.

Definition Screen : nat -> Menu -> View -> nat -> Menu :=
fun t d g i j x => selectBit (before x t) (d j x) (notB (sameN (g i) (g j)))
.

Definition Probe : nat -> Menu -> nat -> View :=
fun t d i x => choose (andB (before x t) (notB (d i x))) x t
.

Definition Discard : nat -> View -> nat -> View :=
fun k f a b => f (Omit k a b)
.

Definition ChainLaw : Prop :=
allN (fun t => allMenu (fun d => allMap (fun g => allN (fun i => allN (fun j => allN (fun l =>
  implies (Serves t d g i j) (implies (Serves t d g j l) (Serves t d g i l))))))))
.

Definition TransferLaw : Prop :=
allN (fun t => allN (fun h => allN (fun m => allMenu (fun d => allMap (fun g =>
  allMenu (fun e => allN (fun i => allN (fun j => allN (fun k => allMap (fun w =>
    implies (InScope t h m d g e) (implies (ltN i m) (implies (ltN j m)
      (implies (Serves t d g i j) (implies (FitsView (addN t h) k e w i)
        (FitsView (addN t h) k e w j)))))))))))))))
.

Definition ScreenLaw : Prop :=
allN (fun t => allN (fun h => allN (fun m => allMenu (fun d => allMap (fun g => allN (fun i =>
  InScope t h m d g (Screen t d g i)))))))
.

Definition ProbeLaw : Prop :=
allN (fun t => allN (fun h => allMenu (fun d => allMap (fun g => allN (fun i => allN (fun j =>
  implies (ltN zero h)
    (iffP (FitsView (addN t h) (successor t) (Screen t d g i) (Probe t d i) j)
      (Serves t d g i j))))))))
.

Definition GapLaw : Prop :=
allN (fun t => allN (fun h => allN (fun m => allMenu (fun d => allMap (fun g =>
  allN (fun r => allMap (fun f => allN (fun i =>
    implies (ltN zero h) (implies (ltN i m)
      (implies (allN (fun j => implies (ltN j r) (deny (Serves t d g i (f j)))))
        (both (Has (addN t h) m (successor t) (Screen t d g i) (Probe t d i))
          (deny (Has (addN t h) r (successor t) (Pull f (Screen t d g i)) (Probe t d i))))))))))))))
.

Definition ExactLaw : Prop :=
allN (fun t => allN (fun h => allN (fun m => allMenu (fun d => allMap (fun g =>
  allN (fun r => allMap (fun f => implies (ltN zero h)
    (iffP (Sound t h m d g r f)
      (both (Fits r m f) (Covers t m d g r f))))))))))
.

Definition CostsLaw : Prop :=
allN (fun t => allN (fun h => allN (fun m => allMenu (fun d => allMap (fun g =>
  allN (fun r => allMap (fun f => allMenu (fun e => allN (fun k =>
    implies (Sound t h m d g r f) (implies (InScope t h m d g e)
      (iffP (Cost (addN t h) m e k) (Cost (addN t h) r (Pull f e) k))))))))))))
.

Definition ExchangeLaw : Prop :=
allN (fun t => allN (fun m => allMenu (fun d => allMap (fun g =>
  allN (fun r => allMap (fun f => allN (fun s => allMap (fun p =>
    implies (Fits r m f) (implies (Fits s m p) (implies (Covers t m d g r f)
      (implies (Tight t d g r f) (implies (Covers t m d g s p)
        (allN (fun a => implies (ltN a r) (someN (fun b => both (ltN b s)
          (both (Serves t d g (f a) (p b)) (Serves t d g (p b) (f a)))))))))))))))))))
.

Definition BudgetLaw : Prop :=
allN (fun t => allN (fun m => allMenu (fun d => allMap (fun g =>
  allN (fun r => allMap (fun f => allN (fun s => allMap (fun p =>
    implies (Fits r m f) (implies (Covers t m d g r f) (implies (Tight t d g r f)
      (implies (Fits s m p) (implies (Covers t m d g s p) (leN r s)))))))))))))
.

Definition DiscardLaw : Prop :=
allN (fun t => allN (fun m => allMenu (fun d => allMap (fun g => allN (fun k =>
  allMap (fun f => allN (fun a => allN (fun b =>
    implies (Fits (successor k) m f) (implies (Covers t m d g (successor k) f)
      (implies (ltN a (successor k)) (implies (ltN b (successor k)) (implies (neN a b)
        (implies (Serves t d g (f a) (f b))
          (both (Fits k m (Discard k f a)) (Covers t m d g k (Discard k f a))))))))))))))))
.

Definition PriceLaw : Prop :=
allN (fun t => allN (fun h => allN (fun m => allMenu (fun d => allMap (fun g =>
  allN (fun r => allMap (fun f => implies (ltN zero h)
    (iffP (Smallest t h m d g r f)
      (both (Fits r m f) (both (Covers t m d g r f) (Tight t d g r f)))))))))))
.

Definition StillLaw : Prop :=
allN (fun t => allN (fun h => allN (fun h2 => allN (fun m => allMenu (fun d =>
  allMap (fun g => allN (fun r => allMap (fun f => implies (ltN zero h) (implies (ltN zero h2)
    (iffP (Smallest t h m d g r f) (Smallest t h2 m d g r f)))))))))))
.

Lemma reflexive_quote t d g i : Serves t d g i i.
Proof. split;[reflexivity|intros x _ same;exact same]. Qed.

Theorem chain_law : ChainLaw.
Proof.
  intros t d g i j l [e a] [r b]. split;[exact (eq_trans e r)|].
  intros x hx y. exact (b _ hx (a _ hx y)).
Qed.

Theorem transfer_law : TransferLaw.
Proof.
  intros t h m d g e i j k w [same link] hi hj [a sup] row b hb valid.
  pose proof (row _ hb valid) as old.
  destruct (le_lt_dec t (w b)) as [l|l].
  - exact (eq_trans (eq_sym (link _ _ _ hi hj a l valid)) old).
  - exact (eq_trans (eq_sym (same _ _ hj l)) (sup _ l (eq_trans (same _ _ hi l) old))).
Qed.

Lemma seen t d g i j x (h : x<t) : Screen t d g i j x=d j x.
Proof. unfold Screen,selectBit,before. now rewrite (proj2 (Nat.ltb_lt _ _) h). Qed.

Lemma withheld t d g i j x (h : t<=x) :
   Screen t d g i j x=negb (Nat.eqb (g i) (g j)).
Proof. unfold Screen,selectBit,before. now rewrite (proj2 (Nat.ltb_ge _ _) h). Qed.

Theorem screen_law : ScreenLaw.
Proof.
  intros t h m d g i. split.
  - intros j x _ hx. exact (eq_sym (seen _ _ _ _ _ _ hx)).
  - intros j l x _ _ eq hx _. unfold eqB. rewrite (withheld _ _ _ _ _ _ hx),
      (withheld _ _ _ _ _ _ hx),eq. reflexivity.
Qed.

Lemma probe_end t d i : Probe t d i t=t.
Proof. unfold Probe,choose,before. now rewrite Nat.ltb_irrefl. Qed.

Lemma probe_pick t d i x (h : x<t) (fits : d i x=false) : Probe t d i x=x.
Proof.
  unfold Probe,choose,before,andB,notB. now rewrite (proj2 (Nat.ltb_lt _ _) h),fits.
Qed.

Theorem probe_law : ProbeLaw.
Proof.
  intros t h d g i j hh. change (0<h) in hh. split.
  - intro v. split.
    + specialize (v t ltac:(unfold ltN,successor;lia)). rewrite probe_end in v.
      specialize (v ltac:(unfold ltN,addN;lia)). unfold eqB,off in v.
      rewrite withheld in v by lia. apply Bool.negb_false_iff in v. now apply Nat.eqb_eq.
    + intros x hx b. unfold ltN in hx.
      specialize (v x ltac:(unfold ltN,successor;lia)).
      rewrite (probe_pick _ _ _ _ hx b),seen in v by assumption.
      apply v. unfold ltN,addN. lia.
  - intros [eq agree] x _ _.
    assert (tail : Screen t d g i j t=false).
    { rewrite withheld by lia. now rewrite eq,Nat.eqb_refl. }
    unfold Probe,choose,andB,notB,before.
    destruct (Nat.ltb_spec0 x t) as [hx|hx];[|exact tail].
    destruct (d i x) eqn:v;[exact tail|].
    change (Screen t d g i j x=false).
    rewrite seen by exact hx. exact (agree _ hx v).
Qed.

Theorem gap_law : GapLaw.
Proof.
  intros t h m d g r f i hh hi lost. split.
  - exists i. split;[assumption|]. apply (proj2 (probe_law _ _ _ _ _ _ hh)).
    apply reflexive_quote.
  - intros [j [hj u]]. apply (lost j hj).
    exact (proj1 (probe_law t h d g i (f j) hh) u).
Qed.

Theorem exact_law : ExactLaw.
Proof.
  intros t h m d g r f hh. split.
  - intros [range same]. split;[assumption|].
    intros i hi. pose proof (screen_law t h m d g i) as ok.
    assert (a : Has (t+h) m (S t) (Screen t d g i) (Probe t d i)).
    { exists i. split;[exact hi|]. apply (proj2 (probe_law _ _ _ _ _ _ hh)).
      apply reflexive_quote. }
    destruct (proj1 (same _ ok _ _) a) as [j [hj e]].
    exists j. split;[assumption|]. exact (proj1 (probe_law _ _ _ _ _ (f j) hh) e).
  - intros [range cover]. split;[assumption|].
    intros e ad k w. split.
    + intros [i [hi good]]. destruct (cover i hi) as [j [hj sup]].
      exists j. split;[assumption|].
      exact (transfer_law t h m d g e i (f j) k w ad hi (range _ hj) sup good).
    + intros [j [hj good]]. exists (f j). exact (conj (range _ hj) good).
Qed.

Theorem costs_law : CostsLaw.
Proof.
  intros t h m d g r f e k [_ sound] ad.
  assert (same : forall q w,Exposes (t+h) m q e w <-> Exposes (t+h) r q (Pull f e) w).
  { intros q w. split.
    - intro x. apply (proj1 (view_law _ _ _ _ _)).
      intro a. exact (proj2 (view_law _ _ _ _ _) x (proj2 (sound _ ad q w) a)).
    - intro x. apply (proj1 (view_law _ _ _ _ _)).
      intro a. exact (proj2 (view_law _ _ _ _ _) x (proj1 (sound _ ad q w) a)). }
  split.
  - intros [w [b lim]]. exists w. split;[exact (proj1 (same _ _) b)|].
    intros q v z. exact (lim _ _ (proj2 (same _ _) z)).
  - intros [w [b lim]]. exists w. split;[exact (proj2 (same _ _) b)|].
    intros q v z. exact (lim _ _ (proj1 (same _ _) z)).
Qed.

Theorem exchange_law : ExchangeLaw.
Proof.
  intros t m d g r f s p fit fit2 cover tight cover2 a ha.
  destruct (cover2 _ (fit a ha)) as [b [hb sup]].
  destruct (cover _ (fit2 b hb)) as [j [hj sup2]].
  pose proof (tight a j ha hj (chain_law _ _ _ _ _ _ sup sup2)) as z.
  unfold eqN in z. subst j. exists b. exact (conj hb (conj sup sup2)).
Qed.

Theorem budget_law : BudgetLaw.
Proof.
  intros t m d g r f s p range cover tight other bigger.
  apply (injective_count r s (fun a b=>Serves t d g (f a) (p b) /\ Serves t d g (p b) (f a))).
  - exact (exchange_law _ _ _ _ _ _ _ _ range other cover tight bigger).
  - intros a b j ha hb [u _] [_ v]. exact (tight _ _ ha hb (chain_law _ _ _ _ _ _ u v)).
Qed.

Theorem discard_law : DiscardLaw.
Proof.
  intros t m d g k f a b range cover ha hb ne dup. split.
  - intros i hi. apply range. unfold Omit,choose,sameN.
    unfold ltN,successor in *. destruct (Nat.eqb_spec i a);lia.
  - intros i hi. destruct (cover _ hi) as [p [hp sup]].
    destruct (Nat.eq_dec p a) as [eq|diff].
    + subst p. destruct (omit_one k a b hb ha (not_eq_sym ne)) as [j [hj u]].
      exists j. split;[exact hj|]. unfold Discard. rewrite u.
      exact (chain_law _ _ _ _ _ _ sup dup).
    + destruct (omit_one k a p hp ha diff) as [j [hj u]].
      exists j. split;[exact hj|]. unfold Discard. rewrite u. assumption.
Qed.

Theorem price_law : PriceLaw.
Proof.
  intros t h m d g r f hh. split.
  - intros [ok lim]. destruct (proj1 (exact_law _ _ _ _ _ _ _ hh) ok) as [fit c].
    split;[assumption|]. split;[assumption|].
    intros a b ha hb serve.
    destruct (Nat.eq_dec a b) as [eq|ne];[exact eq|].
    destruct r as [|k];[unfold ltN in ha;lia|].
    pose proof (discard_law t m d g k f a b fit c ha hb ne serve) as x.
    specialize (lim k _ (proj2 (exact_law t h m d g k _ hh) x)).
    unfold leN in lim. lia.
  - intros [fit [c ti]]. split.
    + exact (proj2 (exact_law _ _ _ _ _ _ _ hh) (conj fit c)).
    + intros s p ok. destruct (proj1 (exact_law _ _ _ _ _ _ _ hh) ok) as [r2 c2].
      exact (budget_law t m d g r f s p fit c ti r2 c2).
Qed.

Theorem still_law : StillLaw.
Proof.
  intros t h j m d g r f a b.
  exact (iff_trans (price_law t h m d g r f a) (iff_sym (price_law t j m d g r f b))).
Qed.
