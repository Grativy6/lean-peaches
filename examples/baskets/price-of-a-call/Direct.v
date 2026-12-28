From Stdlib Require Import Arith Bool List Lia.
Require Import RunNames Retired CompleteTable Keep Roof Window Faces Radius Count Seven Courier Divider Seal.
Require Import LineItems Shortest Interval Position Quotes Routing Panel Grants Calibration.
Import ListNotations.
Require Import Columns Omissions Edges Bill Frontier.

Definition fortyThree:=43.
Definition readsEnough {T:Type} (P Q:list T -> Prop) m slots (view:Seen) :=
  forall good other, Fits (m+1) slots good -> Fits (m+1) slots other ->
    (forall i, i<=m -> view i=true -> good i=other i) -> knows P Q m good -> knows P Q m other.

Definition VisibleLaw : Prop :=
allProblems (fun _ P Q a b => allN (fun m => allSeen (fun view =>
   implies (leN (plusC a b) m)
     (iffP (readsEnough P Q m (Spaces m a b) view)
       (allN (fun i => implies (leN i m) (eqB (view i) lit)))))))
.

Definition PriceLaw : Prop :=
allProblems (fun _ P Q a b => allN (fun m => allN (fun c =>
    implies (leN (plusC a b) m)
      (iffP (someSeen (fun view => both (readsEnough P Q m (Spaces m a b) view)
                                      (leN (count (successor m) view) c)))
           (leN (successor m) c)))))
.

Definition DirectLaw : Prop :=
allN (fun c =>
   iffP (someSeen (fun view => both (readsEnough reserve reserve fortyTwo fourteen view)
                                     (leN (count fortyThree view) c)))
        (leN fortyThree c))
.

Definition BlankMarksLaw : Prop :=
allProblems (fun _ P Q a b => allN (fun m => allN (fun slots =>
  implies (ltN m (plusC a b)) (readsEnough P Q m slots empty))))
.

Theorem visible_law : VisibleLaw.
Proof.
  intros T P Q a b p u m view room. change (a+b<=m)in room.
  pose proof (proj1 p)as pos. split.
  - intros exactRead i limit. change(i<=m)in limit. change(view i=true).
    destruct (Bool.bool_dec (view i) true) as [e|e]. assumption.
    pose (j:=if Nat.eq_dec i a then 0 else a).
    assert (le:j<=m) by (unfold j;destruct (Nat.eq_dec i a);lia).
    assert (ne:i<>j) by (unfold j;destruct (Nat.eq_dec i a);lia).
    pose (base:=Cell m a b). pose (bad:=fun k=>base (redirect i j k)).
    destruct (rank_law _ _ _ _ _ p u m) as [fit ok].
    assert (also:knows P Q m bad).
    { apply (exactRead base bad fit).
      - intros k h. unfold bad,base. apply fit.
        change(k<m+1)in h. change(redirect i j k<m+1).
        unfold redirect. destruct (Nat.eq_dec k i);lia.
      - intros k _ h. unfold bad,redirect. destruct (Nat.eq_dec k i);congruence.
      - exact ok. }
    assert (same:bad i=bad j)by(unfold bad,redirect;destruct (Nat.eq_dec i i),(Nat.eq_dec j i);congruence).
    pose proof (proj1 (tag_law _ _ _ _ _ p u m bad) also)as required.
    assert (key:Band m a b a)by exact (conj (Nat.le_refl _) room).
    exfalso. apply ne. destruct (Nat.eq_dec i a)as [h|h].
    + assert (ki:Band m a b i) by (rewrite h;exact key). exact (required i j ki le same).
    + assert (ja:j=a)by(unfold j;destruct (Nat.eq_dec i a);congruence).
      assert (kj:Band m a b j)by(now rewrite ja).
      exact (eq_sym (required j i kj limit (eq_sym same))).
  - intros allRead x y _ _ agree good. apply (proj2 (tag_law _ _ _ _ _ p u m _)).
    intros i j live cap eq. assert (bound:i+b<=m) by exact (proj2 live).
    apply (proj1 (tag_law _ _ _ _ _ p u m x) good i j live cap).
    assert (lim:i<=m) by lia.
    exact (eq_trans (agree i lim (allRead i lim)) (eq_trans eq (eq_sym (agree j cap (allRead j cap))))).
Qed.
Lemma full_count n view (h:forall i,i<n->view i=true): count n view=n.
Proof.
  induction n as [|n ih]. reflexivity.
  cbn [count]. rewrite ih by (intros;apply h;lia). rewrite (h n ltac:(lia)). lia.
Qed.
Theorem price_law : PriceLaw.
Proof.
  intros T P Q a b p u m c room.
  pose (eq:=fun view=>visible_law _ _ _ _ _ p u m view room).
  split.
  - intros [v [reads limit]].
    pose proof (full_count (S m) v ltac:(intros i h;apply (proj1 (eq v) reads i);unfold leN;lia))as e.
    exact (Nat.le_trans _ _ _ (Nat.eq_le_incl _ _ (eq_sym e)) limit).
  - intro h. exists (fun _=>true). split.
    + apply (proj2 (eq _)). intros i _. reflexivity.
    + exact (Nat.le_trans _ _ _ (Nat.eq_le_incl _ _ (full_count (S m) (fun _=>true) (fun _ _=>eq_refl))) h).
Qed.
Theorem direct_law : DirectLaw.
Proof.
  intro c. exact (price_law _ _ _ _ _ fixed_law fixed_law 42 c ltac:(change(15+15<=42);lia)).
Qed.
Theorem blank_marks_law : BlankMarksLaw.
Proof.
  intros T P Q a b p u m slots small x other _ _ _ _.
  apply (proj2 (tag_law _ _ _ _ _ p u m other)).
  intros i j active _ _.
  assert (l:a<=i)by exact (proj1 active). assert (r:i+b<=m)by exact (proj2 active).
  change(m<a+b)in small. lia.
Qed.
