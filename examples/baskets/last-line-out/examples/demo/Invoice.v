From Stdlib Require Import Arith Bool Lia List.
Import ListNotations.
Require Import RunNames LineItems EveryQuote DecisionTime AllPairs BeforeGroups RuleBook SameScore Overcount EditPrice BatchChange.

Fixpoint allTests (n:nat) (p:nat -> bool) :=
  match n with 0 => true | S x => allTests x p && p x end.

Lemma allTests_iff n p : allTests n p=true <-> forall i,i<n -> p i=true.
Proof.
  induction n as [|n ih].
  - split;intros;try reflexivity;lia.
  - cbn [allTests]. rewrite Bool.andb_true_iff,ih. split.
    + intros [h l] i hi. destruct (Nat.eq_dec i n) as [->|ne];[exact l|apply h;lia].
    + intro h. split;[intros i hi|];apply h;lia.
Qed.

Fixpoint oneTest (n:nat) (p:nat -> bool) :=
  match n with 0 => false | S x => oneTest x p || p x end.

Lemma oneTest_sound n p : oneTest n p=true -> exists i,i<n /\ p i=true.
Proof.
  induction n as [|n ih];intro yes;[discriminate|].
  cbn [oneTest] in yes. apply Bool.orb_true_iff in yes. destruct yes as [yes|yes].
  - destruct (ih yes) as [i [h e]]. exists i. split;[lia|exact e].
  - exists n. split;[lia|exact yes].
Qed.

Definition pairs k (s:Mark) (p:Menu) :=
  allTests k (fun i => allTests k (fun j => negb (s i && s j && negb (sameN i j)) || p i j)).

Lemma pairs_ok k s p (yes:pairs k s p=true) i j (h:PairIn k s i j) : p i j=true.
Proof.
  destruct h as [a [b [c [e f]]]].
  pose proof (proj1 (allTests_iff _ _) (proj1 (allTests_iff _ _) yes i a) j b) as z.
  unfold sameN in z. rewrite e,f,(proj2 (Nat.eqb_neq _ _) c) in z. exact z.
Qed.

Definition shape k m (d:Menu) (s:Mark) :=
  Twice k s && (FitsInside k (Failed m d (Together k d s)) s &&
    pairs k s (fun i j => FitsInside m (Together k d s) (Joins d i j))).

Lemma shape_ok k m d s (h:shape k m d s=true) : First k m d s.
Proof.
  destruct (proj1 (Bool.andb_true_iff _ _) h) as [a b].
  destruct (proj1 (Bool.andb_true_iff _ _) b) as [e f].
  apply first_law. split;[apply BatchChange.pair_law;exact a|].
  split;[apply inside_law;exact e|].
  intros i j p. apply inside_law. exact (pairs_ok _ _ _ f _ _ p).
Qed.

Definition rowsOK k m d t n (v:Menu) :=
  allTests n (fun i => shape k m d (v i) && FitsInside k (v i) t) &&
    pairs n AllOn (fun i j => negb (FitsInside k (v i) (v j))).
Definition covering k m d t n (v:Menu) :=
  pairs k t (fun i j =>
    let f := Failed m d (Joins d i j) in
    negb (FitsInside k f t) || oneTest n (fun r => FitsInside k (v r) f)).

Definition TableClaim k m d t n (v:Menu) :=
  (forall i,i<n -> First k m d (v i) /\ EveryQuote.Sub k (v i) t) /\
  Irredundant n k v /\
  (forall a, EveryQuote.Sub k a t -> (Interaction k m d a <-> exists i,i<n /\ EveryQuote.Sub k (v i) a)) /\
  (forall a, EveryQuote.Sub k a t -> First k m d a -> exists i,i<n /\ EqualOn k (v i) a).

Theorem certifyTable k m d t n v
    (check:rowsOK k m d t n v=true) (cover:covering k m d t n v=true) :
    TableClaim k m d t n v.
Proof.
  destruct (proj1 (Bool.andb_true_iff _ _) check) as [checkRows apart].
  assert (good:forall i,i<n -> First k m d (v i) /\ EveryQuote.Sub k (v i) t).
  { intros i l. destruct (proj1 (Bool.andb_true_iff _ _) (proj1 (allTests_iff _ _) checkRows i l)) as [a b].
    split;[apply shape_ok|apply inside_law];assumption. }
  assert (routeMap:forall a, EveryQuote.Sub k a t ->
    (Interaction k m d a <-> exists i,i<n /\ EveryQuote.Sub k (v i) a)).
  { intros a sub. split.
    - intro w. destruct (proj1 (pair_test_law _ _ _ _) w) as [i [j [[l [g [ne [r b]]]] route]]].
      assert (sel:PairIn k t i j) by (repeat split;try assumption;apply sub;assumption).
      unfold covering in cover. pose proof (pairs_ok _ _ _ cover _ _ sel) as q.
      assert (z:FitsInside k (Failed m d (Joins d i j)) t=true).
      { apply inside_law. intros x h p. exact (sub x h (route x h p)). }
      cbv beta zeta in q. rewrite z in q.
      destruct (oneTest_sound n (fun c => FitsInside k (v c) (Failed m d (Joins d i j))) q)
        as [c [h yes]]. exists c. split;[exact h|].
      intros x lx p. exact (route x lx (proj1 (inside_law _ _ _) yes x lx p)).
    - intros [i [l h]]. destruct (proj1 (proj1 (good i l))) as [u [p f]].
      exists u. split;[|exact f]. intros x g y. exact (h x g (p x g y)). }
  split;[exact good|]. split.
  - intros i j l g h. destruct (Nat.eq_dec i j) as [e|e];[exact e|].
    assert (sel:PairIn n AllOn i j) by (repeat split;assumption).
    pose proof (pairs_ok _ _ _ apart _ _ sel) as b.
    cbv beta zeta in b. rewrite (proj2 (inside_law _ _ _) h) in b. discriminate.
  - split;[exact routeMap|].
    intros a s h. destruct (proj1 (routeMap a s) (proj1 h)) as [i [l u]].
    assert (back:EveryQuote.Sub k a (v i)).
    { destruct (FitsInside k a (v i)) eqn:e;[apply inside_law;exact e|].
      exfalso. apply (proj2 h (v i));[|exact (proj1 (proj1 (good i l)))].
      split;[exact u|]. intro yes. exact (Bool.diff_false_true (eq_trans (eq_sym e) (proj2 (inside_law _ _ _) yes))). }
    exists i. split;[exact l|]. intros j r.
    specialize (u j r). specialize (back j r). unfold implies,eqB,lit in *.
    destruct (v i j),(a j);intuition congruence.
Qed.

Definition kept k m d t e := PayIf (FitsInside k (Failed m d (Opposite e)) t).

Lemma kept_scope k m d t : Scope m (kept k m d t).
Proof.
  intros s u h. unfold kept,eqN,FitsInside. f_equal. f_equal.
  apply any_ext. intros i l.
  rewrite (failed_same _ _ _ _ (op_m m s u h) i). reflexivity.
Qed.

Definition PriceClaim k m d t old singles extra now :=
  Tally m (kept k m d (fun _ => false))=old /\ Tally m (kept k m d t)=now /\
  SeparateCost k m d t=singles /\ ExtraCost k m d t=extra /\
  Batch k m d t=singles+extra /\ old+(singles+extra)=now.

Theorem certifyPrice k m d t old singles extra now
    (a:Weighted m (kept k m d (fun _ => false))=old)
    (b:Weighted m (kept k m d t)=now)
    (c:Weighted m (Gain k m d t)=singles+extra)
    (e:Weighted m (Excess k m d t)=extra)
    (q:old+(singles+extra)=now) :
    PriceClaim k m d t old singles extra now.
Proof.
  assert (g:Batch k m d t=singles+extra) by exact (eq_trans (proj1 (BatchChange.weight_law _ _ _ _)) c).
  assert (x:ExtraCost k m d t=extra) by exact (eq_trans (proj2 (BatchChange.weight_law _ _ _ _)) e).
  pose proof (ledger_law k m d t) as l. unfold eqN,addN in l.
  split;[exact (eq_trans (SameScore.weight_law _ _ (kept_scope _ _ _ _)) a)|].
  split;[exact (eq_trans (SameScore.weight_law _ _ (kept_scope _ _ _ _)) b)|].
  repeat split;lia.
Qed.

Definition clocks m (w r:View) :=
  allTests m (fun j => lower (r j) m && (sameN (w (r j)) j && sameN (r (w j)) j)).

Definition CaseClaim k m d t (w r:View) (u f:Mark) (old now extra:bool) :=
  Order (m+1) r /\ (forall j,j<m+1 -> w (r j)=j /\ r (w j)=j) /\
  EqualOn m u (Opposite (Early r)) /\ EqualOn k f (Failed m d u) /\
  (Passed k m d (fun _ => false) u <-> old=true) /\ (Passed k m d t u <-> now=true) /\
  (Beyond k t (Failed m d u)=true <-> extra=true).

Theorem certifyCase k m d t (w r:View) (u f:Mark) (old now extra:bool)
    (clock:clocks (m+1) w r=true)
    (marks:allTests m (fun j => Bool.eqb (u j) (Opposite (Early r) j))=true)
    (lines:allTests k (fun i => Bool.eqb (f i) (Failed m d u i))=true)
    (a:FitsInside k (Failed m d u) (fun _ => false)=old)
    (b:FitsInside k (Failed m d u) t=now)
    (x:Beyond k t (Failed m d u)=extra) :
    CaseClaim k m d t w r u f old now extra.
Proof.
  assert (inv:forall j,j<m+1 -> r j<m+1 /\ w (r j)=j /\ r (w j)=j).
  { intros j h. unfold clocks in clock. pose proof (proj1 (allTests_iff _ _) clock j h) as z.
    unfold lower,sameN in z. rewrite !Bool.andb_true_iff,Nat.ltb_lt,!Nat.eqb_eq in z. exact z. }

  split.
  - split;[intros j l;exact (proj1 (inv _ l))|].
    intros i j hi hj g. exact (eq_trans (eq_sym (proj1 (proj2 (inv _ hi))))
      (eq_trans (f_equal w g) (proj1 (proj2 (inv _ hj))))).
  - split;[intros j l;exact (proj2 (inv _ l))|]. split.
    + intros j l. apply Bool.eqb_true_iff. exact (proj1 (allTests_iff _ _) marks _ l).
    + split;[intros j l;apply Bool.eqb_true_iff;exact (proj1 (allTests_iff _ _) lines _ l)|].
      split;[rewrite <-a;symmetry;apply inside_law|].
      split;[rewrite <-b;symmetry;apply inside_law|rewrite x;reflexivity].
Qed.

Theorem noSurprise k m d t old singles now (p:PriceClaim k m d t old singles 0 now) :
    Additive k m d t.
Proof. destruct p as [_ [_ [a [_ [b _]]]]]. unfold Additive,eqN. lia. Qed.

Theorem firstHere k m d t (p:shape k m d t=true) : First k m d t.
Proof. apply shape_ok. assumption. Qed.

Theorem earlier k m d t n v (h:TableClaim k m d t (n+1) v)
    (e:FitsInside k t (v 0)=false) :
    First k m d (v 0) /\ Proper k (v 0) t /\ Interaction k m d t /\ ~First k m d t.
Proof.
  assert (lt:0<n+1) by lia. destruct (proj1 h 0 lt) as [q l].
  assert (s:Proper k (v 0) t).
  { split;[exact l|]. intro b. exact (Bool.diff_false_true (eq_trans (eq_sym e) (proj2 (inside_law _ _ _) b))). }
  split;[exact q|]. split;[exact s|]. split.
  - apply (proj2 (proj1 (proj2 (proj2 h)) t (fun _ _ y => y))). exists 0. auto.
  - intro b. exact (proj2 b _ s (proj1 q)).
Qed.

Definition lines0 (i x : nat) : bool := nth x (nth i [[true;true;false];[true;false;true];[false;true;true]] []) false.
Definition cut0 (i : nat) : bool := nth i [true;true;true] false.
Definition roots0 (i x : nat) : bool := nth x (nth i [[true;true;true]] []) false.
Theorem price_0 : PriceClaim 3 3 lines0 cut0 12 6 6 24.
Proof. exact (certifyPrice 3 3 lines0 cut0 12 6 6 24 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem list_0 : TableClaim 3 3 lines0 cut0 1 roots0.
Proof. exact (certifyTable 3 3 lines0 cut0 1 roots0 eq_refl eq_refl). Qed.
Theorem class_0 : First 3 3 lines0 cut0.
Proof. exact (firstHere 3 3 lines0 cut0 eq_refl). Qed.
Definition word0_0 (i : nat) : nat := nth i [0;1;2;3] 0.
Definition clock0_0 (i : nat) : nat := nth i [0;1;2;3] 0.
Definition late0_0 (i : nat) : bool := nth i [true;true;true] false.
Definition failed0_0 (i : nat) : bool := nth i [true;true;true] false.
Theorem path_0_0 : CaseClaim 3 3 lines0 cut0 word0_0 clock0_0 late0_0 failed0_0 false true true.
Proof. exact (certifyCase 3 3 lines0 cut0 word0_0 clock0_0 late0_0 failed0_0 false true true eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition word0_1 (i : nat) : nat := nth i [0;3;2;1] 0.
Definition clock0_1 (i : nat) : nat := nth i [0;3;2;1] 0.
Definition late0_1 (i : nat) : bool := nth i [true;true;true] false.
Definition failed0_1 (i : nat) : bool := nth i [true;true;true] false.
Theorem path_0_1 : CaseClaim 3 3 lines0 cut0 word0_1 clock0_1 late0_1 failed0_1 false true true.
Proof. exact (certifyCase 3 3 lines0 cut0 word0_1 clock0_1 late0_1 failed0_1 false true true eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
