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
Definition word0_1 (i : nat) : nat := nth i [1;0;3;2] 0.
Definition clock0_1 (i : nat) : nat := nth i [1;0;3;2] 0.
Definition late0_1 (i : nat) : bool := nth i [false;true;true] false.
Definition failed0_1 (i : nat) : bool := nth i [false;false;true] false.
Theorem path_0_1 : CaseClaim 3 3 lines0 cut0 word0_1 clock0_1 late0_1 failed0_1 false true false.
Proof. exact (certifyCase 3 3 lines0 cut0 word0_1 clock0_1 late0_1 failed0_1 false true false eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Definition lines1 (i x : nat) : bool := nth x (nth i [[true;true;false];[true;false;true];[false;true;true]] []) false.
Definition cut1 (i : nat) : bool := nth i [true;true;false] false.
Definition roots1 (i x : nat) : bool := nth x (nth i [] []) false.
Theorem price_1 : PriceClaim 3 3 lines1 cut1 12 4 0 16.
Proof. exact (certifyPrice 3 3 lines1 cut1 12 4 0 16 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem list_1 : TableClaim 3 3 lines1 cut1 0 roots1.
Proof. exact (certifyTable 3 3 lines1 cut1 0 roots1 eq_refl eq_refl). Qed.
Theorem class_1 : Additive 3 3 lines1 cut1.
Proof. exact (noSurprise 3 3 lines1 cut1 12 4 16 price_1). Qed.
Definition word1_0 (i : nat) : nat := nth i [0;2;3;1] 0.
Definition clock1_0 (i : nat) : nat := nth i [0;3;1;2] 0.
Definition late1_0 (i : nat) : bool := nth i [true;true;true] false.
Definition failed1_0 (i : nat) : bool := nth i [true;true;true] false.
Theorem path_1_0 : CaseClaim 3 3 lines1 cut1 word1_0 clock1_0 late1_0 failed1_0 false false false.
Proof. exact (certifyCase 3 3 lines1 cut1 word1_0 clock1_0 late1_0 failed1_0 false false false eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Definition lines2 (i x : nat) : bool := nth x (nth i [[false;true;false;true;false];[true;false;true;true;false];[false;false;true;false;true];[false;false;false;true;true]] []) false.
Definition cut2 (i : nat) : bool := nth i [true;true;true;true] false.
Definition roots2 (i x : nat) : bool := nth x (nth i [[true;true;false;false];[true;false;false;true];[false;false;true;true]] []) false.
Theorem price_2 : PriceClaim 4 5 lines2 cut2 348 132 240 720.
Proof. exact (certifyPrice 4 5 lines2 cut2 348 132 240 720 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem list_2 : TableClaim 4 5 lines2 cut2 3 roots2.
Proof. exact (certifyTable 4 5 lines2 cut2 3 roots2 eq_refl eq_refl). Qed.
Theorem class_2 : First 4 5 lines2 (roots2 0) /\ Proper 4 (roots2 0) cut2 /\ Interaction 4 5 lines2 cut2 /\ ~First 4 5 lines2 cut2.
Proof. exact (earlier 4 5 lines2 cut2 2 roots2 list_2 eq_refl). Qed.
Definition word2_0 (i : nat) : nat := nth i [5;0;1;2;3;4] 0.
Definition clock2_0 (i : nat) : nat := nth i [1;2;3;4;5;0] 0.
Definition late2_0 (i : nat) : bool := nth i [true;true;true;true;false] false.
Definition failed2_0 (i : nat) : bool := nth i [true;true;false;false] false.
Theorem path_2_0 : CaseClaim 4 5 lines2 cut2 word2_0 clock2_0 late2_0 failed2_0 false true true.
Proof. exact (certifyCase 4 5 lines2 cut2 word2_0 clock2_0 late2_0 failed2_0 false true true eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition word2_1 (i : nat) : nat := nth i [4;0;1;2;3;5] 0.
Definition clock2_1 (i : nat) : nat := nth i [1;2;3;4;0;5] 0.
Definition late2_1 (i : nat) : bool := nth i [true;true;true;false;true] false.
Definition failed2_1 (i : nat) : bool := nth i [false;false;true;false] false.
Theorem path_2_1 : CaseClaim 4 5 lines2 cut2 word2_1 clock2_1 late2_1 failed2_1 false true false.
Proof. exact (certifyCase 4 5 lines2 cut2 word2_1 clock2_1 late2_1 failed2_1 false true false eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Definition lines3 (i x : nat) : bool := nth x (nth i [[true;true;false;true;false];[true;false;true;true;false];[false;true;false;false;true];[false;false;true;false;true];[false;false;false;true;true]] []) false.
Definition cut3 (i : nat) : bool := nth i [true;true;true;true;true] false.
Definition roots3 (i x : nat) : bool := nth x (nth i [[true;true;false;false;false];[false;false;true;true;false];[false;false;true;false;true];[false;false;false;true;true]] []) false.
Theorem price_3 : PriceClaim 5 5 lines3 cut3 348 96 276 720.
Proof. exact (certifyPrice 5 5 lines3 cut3 348 96 276 720 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem list_3 : TableClaim 5 5 lines3 cut3 4 roots3.
Proof. exact (certifyTable 5 5 lines3 cut3 4 roots3 eq_refl eq_refl). Qed.
Theorem class_3 : First 5 5 lines3 (roots3 0) /\ Proper 5 (roots3 0) cut3 /\ Interaction 5 5 lines3 cut3 /\ ~First 5 5 lines3 cut3.
Proof. exact (earlier 5 5 lines3 cut3 3 roots3 list_3 eq_refl). Qed.
Definition word3_0 (i : nat) : nat := nth i [5;0;1;2;3;4] 0.
Definition clock3_0 (i : nat) : nat := nth i [1;2;3;4;5;0] 0.
Definition late3_0 (i : nat) : bool := nth i [true;true;true;true;false] false.
Definition failed3_0 (i : nat) : bool := nth i [true;true;false;false;false] false.
Theorem path_3_0 : CaseClaim 5 5 lines3 cut3 word3_0 clock3_0 late3_0 failed3_0 false true true.
Proof. exact (certifyCase 5 5 lines3 cut3 word3_0 clock3_0 late3_0 failed3_0 false true true eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition word3_1 (i : nat) : nat := nth i [1;2;3;4;5;0] 0.
Definition clock3_1 (i : nat) : nat := nth i [5;0;1;2;3;4] 0.
Definition late3_1 (i : nat) : bool := nth i [false;false;false;false;false] false.
Definition failed3_1 (i : nat) : bool := nth i [false;false;false;false;false] false.
Theorem path_3_1 : CaseClaim 5 5 lines3 cut3 word3_1 clock3_1 late3_1 failed3_1 true true false.
Proof. exact (certifyCase 5 5 lines3 cut3 word3_1 clock3_1 late3_1 failed3_1 true true false eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Definition lines4 (i x : nat) : bool := nth x (nth i [[true;false;false];[false;true;false];[false;false;true]] []) false.
Definition cut4 (i : nat) : bool := nth i [true;true;true] false.
Definition roots4 (i x : nat) : bool := nth x (nth i [[true;true;false];[true;false;true];[false;true;true]] []) false.
Theorem price_4 : PriceClaim 3 3 lines4 cut4 6 6 12 24.
Proof. exact (certifyPrice 3 3 lines4 cut4 6 6 12 24 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem list_4 : TableClaim 3 3 lines4 cut4 3 roots4.
Proof. exact (certifyTable 3 3 lines4 cut4 3 roots4 eq_refl eq_refl). Qed.
Theorem class_4 : First 3 3 lines4 (roots4 0) /\ Proper 3 (roots4 0) cut4 /\ Interaction 3 3 lines4 cut4 /\ ~First 3 3 lines4 cut4.
Proof. exact (earlier 3 3 lines4 cut4 2 roots4 list_4 eq_refl). Qed.
Definition word4_0 (i : nat) : nat := nth i [3;0;1;2] 0.
Definition clock4_0 (i : nat) : nat := nth i [1;2;3;0] 0.
Definition late4_0 (i : nat) : bool := nth i [true;true;false] false.
Definition failed4_0 (i : nat) : bool := nth i [true;true;false] false.
Theorem path_4_0 : CaseClaim 3 3 lines4 cut4 word4_0 clock4_0 late4_0 failed4_0 false true true.
Proof. exact (certifyCase 3 3 lines4 cut4 word4_0 clock4_0 late4_0 failed4_0 false true true eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition word4_1 (i : nat) : nat := nth i [3;0;1;2] 0.
Definition clock4_1 (i : nat) : nat := nth i [1;2;3;0] 0.
Definition late4_1 (i : nat) : bool := nth i [true;true;false] false.
Definition failed4_1 (i : nat) : bool := nth i [true;true;false] false.
Theorem path_4_1 : CaseClaim 3 3 lines4 cut4 word4_1 clock4_1 late4_1 failed4_1 false true true.
Proof. exact (certifyCase 3 3 lines4 cut4 word4_1 clock4_1 late4_1 failed4_1 false true true eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Definition lines5 (i x : nat) : bool := nth x (nth i [[true];[true]] []) false.
Definition cut5 (i : nat) : bool := nth i [true;true] false.
Definition roots5 (i x : nat) : bool := nth x (nth i [[true;true]] []) false.
Theorem price_5 : PriceClaim 2 1 lines5 cut5 1 0 1 2.
Proof. exact (certifyPrice 2 1 lines5 cut5 1 0 1 2 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem list_5 : TableClaim 2 1 lines5 cut5 1 roots5.
Proof. exact (certifyTable 2 1 lines5 cut5 1 roots5 eq_refl eq_refl). Qed.
Theorem class_5 : First 2 1 lines5 cut5.
Proof. exact (firstHere 2 1 lines5 cut5 eq_refl). Qed.
Definition word5_0 (i : nat) : nat := nth i [0;1] 0.
Definition clock5_0 (i : nat) : nat := nth i [0;1] 0.
Definition late5_0 (i : nat) : bool := nth i [true] false.
Definition failed5_0 (i : nat) : bool := nth i [true;true] false.
Theorem path_5_0 : CaseClaim 2 1 lines5 cut5 word5_0 clock5_0 late5_0 failed5_0 false true true.
Proof. exact (certifyCase 2 1 lines5 cut5 word5_0 clock5_0 late5_0 failed5_0 false true true eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Definition lines6 (i x : nat) : bool := nth x (nth i [] []) false.
Definition cut6 (i : nat) : bool := nth i [] false.
Definition roots6 (i x : nat) : bool := nth x (nth i [] []) false.
Theorem price_6 : PriceClaim 0 0 lines6 cut6 1 0 0 1.
Proof. exact (certifyPrice 0 0 lines6 cut6 1 0 0 1 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem list_6 : TableClaim 0 0 lines6 cut6 0 roots6.
Proof. exact (certifyTable 0 0 lines6 cut6 0 roots6 eq_refl eq_refl). Qed.
Theorem class_6 : Additive 0 0 lines6 cut6.
Proof. exact (noSurprise 0 0 lines6 cut6 1 0 1 price_6). Qed.
Definition word6_0 (i : nat) : nat := nth i [0] 0.
Definition clock6_0 (i : nat) : nat := nth i [0] 0.
Definition late6_0 (i : nat) : bool := nth i [] false.
Definition failed6_0 (i : nat) : bool := nth i [] false.
Theorem path_6_0 : CaseClaim 0 0 lines6 cut6 word6_0 clock6_0 late6_0 failed6_0 true true false.
Proof. exact (certifyCase 0 0 lines6 cut6 word6_0 clock6_0 late6_0 failed6_0 true true false eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Definition lines7 (i x : nat) : bool := nth x (nth i [[]] []) false.
Definition cut7 (i : nat) : bool := nth i [true] false.
Definition roots7 (i x : nat) : bool := nth x (nth i [] []) false.
Theorem price_7 : PriceClaim 1 0 lines7 cut7 0 1 0 1.
Proof. exact (certifyPrice 1 0 lines7 cut7 0 1 0 1 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem list_7 : TableClaim 1 0 lines7 cut7 0 roots7.
Proof. exact (certifyTable 1 0 lines7 cut7 0 roots7 eq_refl eq_refl). Qed.
Theorem class_7 : Additive 1 0 lines7 cut7.
Proof. exact (noSurprise 1 0 lines7 cut7 0 1 1 price_7). Qed.
Definition word7_0 (i : nat) : nat := nth i [0] 0.
Definition clock7_0 (i : nat) : nat := nth i [0] 0.
Definition late7_0 (i : nat) : bool := nth i [] false.
Definition failed7_0 (i : nat) : bool := nth i [true] false.
Theorem path_7_0 : CaseClaim 1 0 lines7 cut7 word7_0 clock7_0 late7_0 failed7_0 false true false.
Proof. exact (certifyCase 1 0 lines7 cut7 word7_0 clock7_0 late7_0 failed7_0 false true false eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Definition lines8 (i x : nat) : bool := nth x (nth i [[true;true;true;false];[true;true;false;true];[true;false;true;true];[false;true;true;true]] []) false.
Definition cut8 (i : nat) : bool := nth i [true;true;true;true] false.
Definition roots8 (i x : nat) : bool := nth x (nth i [[true;true;true;true]] []) false.
Theorem price_8 : PriceClaim 4 4 lines8 cut8 72 24 24 120.
Proof. exact (certifyPrice 4 4 lines8 cut8 72 24 24 120 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem list_8 : TableClaim 4 4 lines8 cut8 1 roots8.
Proof. exact (certifyTable 4 4 lines8 cut8 1 roots8 eq_refl eq_refl). Qed.
Theorem class_8 : First 4 4 lines8 cut8.
Proof. exact (firstHere 4 4 lines8 cut8 eq_refl). Qed.
Definition word8_0 (i : nat) : nat := nth i [0;1;2;3;4] 0.
Definition clock8_0 (i : nat) : nat := nth i [0;1;2;3;4] 0.
Definition late8_0 (i : nat) : bool := nth i [true;true;true;true] false.
Definition failed8_0 (i : nat) : bool := nth i [true;true;true;true] false.
Theorem path_8_0 : CaseClaim 4 4 lines8 cut8 word8_0 clock8_0 late8_0 failed8_0 false true true.
Proof. exact (certifyCase 4 4 lines8 cut8 word8_0 clock8_0 late8_0 failed8_0 false true true eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition word8_1 (i : nat) : nat := nth i [0;1;2;3;4] 0.
Definition clock8_1 (i : nat) : nat := nth i [0;1;2;3;4] 0.
Definition late8_1 (i : nat) : bool := nth i [true;true;true;true] false.
Definition failed8_1 (i : nat) : bool := nth i [true;true;true;true] false.
Theorem path_8_1 : CaseClaim 4 4 lines8 cut8 word8_1 clock8_1 late8_1 failed8_1 false true true.
Proof. exact (certifyCase 4 4 lines8 cut8 word8_1 clock8_1 late8_1 failed8_1 false true true eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Definition lines9 (i x : nat) : bool := nth x (nth i [[true;false];[true;true];[false;true]] []) false.
Definition cut9 (i : nat) : bool := nth i [true;true;false] false.
Definition roots9 (i x : nat) : bool := nth x (nth i [] []) false.
Theorem price_9 : PriceClaim 3 2 lines9 cut9 2 1 0 3.
Proof. exact (certifyPrice 3 2 lines9 cut9 2 1 0 3 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem list_9 : TableClaim 3 2 lines9 cut9 0 roots9.
Proof. exact (certifyTable 3 2 lines9 cut9 0 roots9 eq_refl eq_refl). Qed.
Theorem class_9 : Additive 3 2 lines9 cut9.
Proof. exact (noSurprise 3 2 lines9 cut9 2 1 3 price_9). Qed.
Definition word9_0 (i : nat) : nat := nth i [0;1;2] 0.
Definition clock9_0 (i : nat) : nat := nth i [0;1;2] 0.
Definition late9_0 (i : nat) : bool := nth i [true;true] false.
Definition failed9_0 (i : nat) : bool := nth i [true;true;true] false.
Theorem path_9_0 : CaseClaim 3 2 lines9 cut9 word9_0 clock9_0 late9_0 failed9_0 false false false.
Proof. exact (certifyCase 3 2 lines9 cut9 word9_0 clock9_0 late9_0 failed9_0 false false false eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Definition lines10 (i x : nat) : bool := nth x (nth i [[];[];[]] []) false.
Definition cut10 (i : nat) : bool := nth i [true;true;true] false.
Definition roots10 (i x : nat) : bool := nth x (nth i [[true;true;true]] []) false.
Theorem price_10 : PriceClaim 3 0 lines10 cut10 0 0 1 1.
Proof. exact (certifyPrice 3 0 lines10 cut10 0 0 1 1 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem list_10 : TableClaim 3 0 lines10 cut10 1 roots10.
Proof. exact (certifyTable 3 0 lines10 cut10 1 roots10 eq_refl eq_refl). Qed.
Theorem class_10 : First 3 0 lines10 cut10.
Proof. exact (firstHere 3 0 lines10 cut10 eq_refl). Qed.
Definition word10_0 (i : nat) : nat := nth i [0] 0.
Definition clock10_0 (i : nat) : nat := nth i [0] 0.
Definition late10_0 (i : nat) : bool := nth i [] false.
Definition failed10_0 (i : nat) : bool := nth i [true;true;true] false.
Theorem path_10_0 : CaseClaim 3 0 lines10 cut10 word10_0 clock10_0 late10_0 failed10_0 false true true.
Proof. exact (certifyCase 3 0 lines10 cut10 word10_0 clock10_0 late10_0 failed10_0 false true true eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Definition lines11 (i x : nat) : bool := nth x (nth i [[true;false;false;false;false];[false;true;false;false;false];[false;false;true;false;false];[false;false;false;true;false];[false;false;false;false;true];[true;true;false;false;false];[true;false;true;false;false];[false;true;true;false;false]] []) false.
Definition cut11 (i : nat) : bool := nth i [true;true;true;true;true;true;true;true] false.
Definition roots11 (i x : nat) : bool := nth x (nth i [[true;false;false;true;false;false;false;false];[false;true;false;true;false;false;false;false];[false;false;true;true;false;false;false;false];[true;false;false;false;true;false;false;false];[false;true;false;false;true;false;false;false];[false;false;true;false;true;false;false;false];[false;false;false;true;true;false;false;false];[true;true;false;false;false;true;false;false];[true;false;true;false;false;false;true;false];[false;true;true;false;false;false;false;true]] []) false.
Theorem price_11 : PriceClaim 8 5 lines11 cut11 120 120 480 720.
Proof. exact (certifyPrice 8 5 lines11 cut11 120 120 480 720 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem list_11 : TableClaim 8 5 lines11 cut11 10 roots11.
Proof. exact (certifyTable 8 5 lines11 cut11 10 roots11 eq_refl eq_refl). Qed.
Theorem class_11 : First 8 5 lines11 (roots11 0) /\ Proper 8 (roots11 0) cut11 /\ Interaction 8 5 lines11 cut11 /\ ~First 8 5 lines11 cut11.
Proof. exact (earlier 8 5 lines11 cut11 9 roots11 list_11 eq_refl). Qed.
Definition word11_0 (i : nat) : nat := nth i [2;3;5;0;1;4] 0.
Definition clock11_0 (i : nat) : nat := nth i [3;4;0;1;5;2] 0.
Definition late11_0 (i : nat) : bool := nth i [true;false;false;true;false] false.
Definition failed11_0 (i : nat) : bool := nth i [true;false;false;true;false;false;false;false] false.
Theorem path_11_0 : CaseClaim 8 5 lines11 cut11 word11_0 clock11_0 late11_0 failed11_0 false true true.
Proof. exact (certifyCase 8 5 lines11 cut11 word11_0 clock11_0 late11_0 failed11_0 false true true eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
