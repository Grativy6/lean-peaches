From Stdlib Require Import Arith Bool List Lia.
Require Import RunNames Retired CompleteTable Keep Roof Window Faces Radius Count Seven Courier Divider Seal.
Require Import LineItems Shortest Interval Position Quotes Routing Panel Grants Calibration.
Import ListNotations.
Require Import Columns.
Definition Detect : nat -> nat -> nat -> nat -> Panel -> Panel -> Prop :=
fun m a b n f q => allN (fun i => allN (fun j =>
   implies (Band m a b i) (implies (leN j m)
     (implies (neN i j) (Diverge n f q i j)))))
.

Definition FitsCalls : nat -> nat -> Panel -> Panel -> (nat -> nat) -> Prop :=
fun m n f q tag => allN (fun i => allN (fun j =>
  implies (leN i m) (implies (leN j m) (implies (eqN (tag i) (tag j))
    (allN (fun t => implies (ltN t n) (implies (eqB (q t i) lit)
      (implies (eqB (q t j) lit) (eqB (f t i) (f t j))))))))))
.

Definition reliable {T:Type} (P Q:list T->Prop) (m n slots:nat) (f q:Panel):=
  forall tag, Fits (m+1) slots tag -> FitsCalls m n f q tag -> knows P Q m tag.

Definition SoundLaw : Prop :=
allProblems (fun _ P Q _ _ => allN (fun m => allN (fun n => allPanels (fun f =>
  allPanels (fun q => implies (recorded P Q m n f)
    (allMap (fun tag => implies (knows P Q m tag) (FitsCalls m n f q tag))))))))
.

Definition ExactLaw : Prop :=
allProblems (fun _ P Q a b => allN (fun m => allN (fun n => allPanels (fun f =>
  allPanels (fun q => implies (recorded P Q m n f) (implies (Detect m a b n f q)
    (allMap (fun tag => iffP (FitsCalls m n f q tag) (knows P Q m tag)))))))))
.

Definition MissLaw : Prop :=
allProblems (fun _ P Q a b => allN (fun m => allN (fun n => allPanels (fun f =>
  allPanels (fun q => implies (recorded P Q m n f)
    (iffP (reliable P Q m n (Spaces m a b) f q) (Detect m a b n f q)))))))
.

Definition QueryLaw : Prop :=
allProblems (fun _ P Q a b => allN (fun m => allN (fun n => allPanels (fun f =>
  allPanels (fun q => implies (recorded P Q m n f)
    (implies (Detect m a b n f q) (implies (ltN zero (Stretch m a b))
      (leN (Spaces m a b) (plusC n n)))))))))
.

Theorem sound_law : SoundLaw.
Proof.
  intros T P Q a b p u m n f q actual tag h i j hi hj e t k _ _.
  exact (signal_law _ _ _ _ _ p u m n f actual tag h i j hi hj e t k).
Qed.
Theorem exact_law : ExactLaw.
Proof.
  intros T P Q a b p u m n f q actual sep tag. split.
  - intro ok. apply (proj2 (tag_law _ _ _ _ _ p u m tag)).
    intros i j active cap equal. destruct (Nat.eq_dec i j)as [e|e]. exact e.
    destruct (sep i j active cap e)as [t [l [x [y d]]]].
    assert (hi:i+b<=m)by exact (proj2 active).
    exfalso. exact (d (ok i j ltac:(unfold leN;lia) cap equal t l x y)).
  - exact (sound_law _ _ _ _ _ p u m n f q actual tag).
Qed.

Theorem miss_law : MissLaw.
Proof.
  intros T P Q a b p u m n f q actual. split.
  - intros reliableHere i j active cap diff.
    assert (hi:i+b<=m)by exact (proj2 active).
    change (i<>j)in diff. change (j<=m)in cap.
    destruct (LineItems.finite_search n (fun t=> q t i=true /\ q t j=true /\ f t i<>f t j)
        ltac:(intro t;cbv beta;destruct (q t i),(q t j),(f t i),(f t j);
          first [left;intuition congruence|right;intuition congruence])) as [[t [l v]]|no].
    + exists t. exact (conj l v).
    + assert (unlike:forall t,t<n->q t i=true->q t j=true->f t i=f t j).
      { intros t l x y. destruct (Bool.bool_dec (f t i) (f t j))as [e|e]. exact e.
        exfalso. exact (no t l (conj x (conj y e))). }
      destruct (rank_law _ _ _ _ _ p u m)as [fit ok].
      pose proof (proj1 (tag_law _ _ _ _ _ p u m _) ok)as once.
      pose (bad:=fun k => Cell m a b (redirect j i k)).
      assert (agrees:knows P Q m bad).
      { apply reliableHere.
        - intros k h. unfold bad. apply fit. change (k<m+1)in h. change (redirect j i k<m+1). unfold redirect. destruct (Nat.eq_dec k j);lia.
        - intros x y hx hy eq t l ax ay.
          unfold eqN,bad,redirect in eq. unfold eqB.
          destruct (Nat.eq_dec x j)as [xs|xs],(Nat.eq_dec y j)as [ys|ys].
          + now rewrite xs,ys.
          + assert (yi:i=y)by exact (once _ _ active hy eq).
            subst y x. symmetry. exact (unlike _ l ay ax).
          + assert (xi:i=x)by exact (once _ _ active hx (eq_sym eq)).
            subst x y. exact (unlike _ l ax ay).
          + exact (signal_law _ _ _ _ _ p u m n f actual _ ok x y hx hy eq t l). }
      assert (e:bad i=bad j).
      { unfold bad,redirect. destruct (Nat.eq_dec i j),(Nat.eq_dec j j);congruence. }
      exfalso. exact (diff (proj1 (tag_law _ _ _ _ _ p u m bad) agrees i j active cap e)).
  - intros sep tag _ passed.
    exact (proj1 (exact_law _ _ _ _ _ p u m n f q actual sep tag) passed).
Qed.
Lemma fullMask {m a b n} {f q} (sep:Detect m a b n f q) :
    distinguishes m a b n f.
Proof.
  intros i j hit cap diff. destruct (sep i j hit cap diff)as [t [l [_ [_ e]]]].
  exists t. exact (conj l e).
Qed.
Theorem query_law : QueryLaw.
Proof.
  intros T P Q a b p u m n f q actual sep live.
  exact (Panel.floor_law _ _ _ _ _ p u m n f actual (fullMask sep) live).
Qed.
