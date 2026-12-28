From Stdlib Require Import Arith Bool List Lia.
Require Import RunNames LineItems Shortest Interval Position Routing Panel.
Require Import Retired CompleteTable Keep Roof Window Faces Radius Count Seven Courier Divider Seal Quotes Grants.

Definition fourteen := 14.
Definition fortyTwo := 42.
Definition redirect i j k := if Nat.eq_dec k i then j else k.
Definition catches {T:Type} (P Q:list T->Prop) m slots n (f:Panel) :=
  forall tag, Fits (m+1) slots tag -> passesPanel m n f tag -> knows P Q m tag.
Definition suite {T:Type} (P Q:list T->Prop) m slots n :=
  exists f, recorded P Q m n f /\ catches P Q m slots n f.

Definition SignalLaw : Prop :=
allProblems (fun _ P Q _ _ => allN (fun m => allN (fun n => allPanels (fun f =>
  implies (recorded P Q m n f) (allMap (fun tag =>
    implies (knows P Q m tag) (passesPanel m n f tag)))))))
.

Definition CatchLaw : Prop :=
allProblems (fun _ P Q a b => allN (fun m => allN (fun n => allPanels (fun f =>
  implies (recorded P Q m n f)
    (iffP (catches P Q m (Spaces m a b) n f) (distinguishes m a b n f))))))
.

Definition SuiteLaw : Prop :=
allProblems (fun _ P Q a b => allN (fun m => allN (fun n =>
   iffP (suite P Q m (Spaces m a b) n) (enough m a b n))))
.

Definition FortyTwoLaw : Prop :=
both (possible reserve reserve fortyTwo (power four))
  (both (deny (possible reserve reserve fortyTwo (power three)))
    (allN (fun n => iffP (suite reserve reserve fortyTwo fourteen n) (leN seven n))))
.

Theorem signal_law : SignalLaw.
Proof.
  intros T P Q a b p q m n f actual tag [g read] i j u v same t l.
  destruct (actual t l)as [xs [len view]].
  assert (e:f t i=true <-> f t j=true).
  { rewrite (view i),(view j),<-(read xs len i u),<-(read xs len j v),same. tauto. }
  destruct (f t i),(f t j);intuition congruence.
Qed.
Theorem catch_law : CatchLaw.
Proof.
  intros T P Q a b p q m n f actual. split.
  - intros catchesAll i j live cap diff.
    destruct (LineItems.finite_search n (fun t=>f t i<>f t j)
      ltac:(intro k;destruct (Bool.bool_dec (f k i) (f k j));[right|left];congruence))
      as [[t [l d]]|same].
    + exists t. auto.
    + assert (eq:forall t,t<n->f t i=f t j).
      { intros t l. specialize (same t l). destruct (Bool.bool_dec (f t i) (f t j));tauto. }
      assert (moved:forall k,k<=m->redirect i j k<=m /\ forall t,t<n -> f t k=f t (redirect i j k)).
      { intros k h. unfold redirect. destruct (Nat.eq_dec k i)as [e|e].
        - subst k. exact (conj cap eq).
        - split;auto. }
      destruct (rank_law _ _ _ _ _ p q m)as [bound knowsCell].
      pose proof (signal_law _ _ _ _ _ p q m n f actual _ knowsCell)as works.
      pose (bad:=fun k=>Cell m a b (redirect i j k)).
      assert (accepted:knows P Q m bad).
      { apply catchesAll.
        - intros k h. unfold bad. apply bound.
          change (k < m+1)in h. change (redirect i j k < m+1). pose proof (proj1 (moved k ltac:(lia))). lia.
        - intros x y u v link t l.
          rewrite (proj2 (moved x u) t l),(proj2 (moved y v) t l).
          exact (works _ _ (proj1 (moved x u)) (proj1 (moved y v)) link t l). }
      assert (stamp : bad i=bad j).
      { unfold bad,redirect. destruct (Nat.eq_dec i i),(Nat.eq_dec j i);congruence. }
      exfalso. exact (diff (proj1 (tag_law _ _ _ _ _ p q m bad) accepted i j live cap stamp)).
  - intros uniq tag _ pass. exact (proj1 (challenge_law _ _ _ _ _ p q m n f actual uniq tag) pass).
Qed.
Theorem suite_law : SuiteLaw.
Proof.
  intros T P Q a b p q m n. split.
  - intros [f [actual good]]. apply (proj1 (panel_law _ _ _ _ _ p q m n)).
    exists f. exact (conj actual (proj1 (catch_law _ _ _ _ _ p q m n f actual) good)).
  - intro h. destruct (proj2 (panel_law _ _ _ _ _ p q m n) h)as [f [actual uniq]].
    exists f. exact (conj actual (proj2 (catch_law _ _ _ _ _ p q m n f actual) uniq)).
Qed.
Theorem forty_two_law : FortyTwoLaw.
Proof.
  split.
  - apply (proj2 (record_law 42 4)). change (14<=16). lia.
  - split.
    + intro h. pose proof (proj1 (record_law 42 3) h)as e. change(14<=8)in e. lia.
    + intro n. apply (iff_trans (suite_law _ _ _ _ _ fixed_law fixed_law 42 n)).
      change ((13=0 \/ 14<=n+n)<->7<=n). lia.
Qed.
