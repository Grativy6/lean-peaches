From Stdlib Require Import Arith Bool Lia List.
Import ListNotations.
Require Import RunNames LineItems EveryQuote DecisionTime AllPairs BeforeGroups RuleBook SameScore Overcount EditPrice BatchChange MatchRows.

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

Definition irreducible k m (d:Menu) :=
  pairs k AllOn (fun i j => negb (FitsInside m (d i) (d j))).

Theorem frame k m d (s:shape k m d AllOn=true)
    (a:irreducible k m d=true) : FullBatch k m d.
Proof.
  split;[|apply shape_ok;exact s]. intros i j l g sub.
  destruct (Nat.eq_dec i j) as [e|e];[assumption|].
  assert (sel:PairIn k AllOn i j) by (repeat split;assumption).
  pose proof (pairs_ok _ _ _ a _ _ sel) as b.
  cbv beta zeta in b. rewrite (proj2 (inside_law _ _ _) sub) in b. discriminate.
Qed.

Definition gap k (d:Menu) i x := Venue k d x && negb (d i x).
Definition needed k (d:Menu) x y :=
  (sameN x y && allTests k (fun i => d i x)) ||
  anyIndex k (fun i => gap k d i x &&
    anyIndex k (fun j => negb (sameN i j) && gap k d j y)).

Lemma check_gap k d i x (l:i<k) :
    gap k d i x=true <-> Hole k d i x.
Proof.
  unfold gap,Hole,both,eqB,off,lit,ltN. rewrite Bool.andb_true_iff,Bool.negb_true_iff. tauto.
Qed.

Lemma needed_iff m k d x y (l:x<m) (g:y<m) :
    needed k d x y=true <-> RowToken k m d x y.
Proof.
  unfold needed. rewrite Bool.orb_true_iff,Bool.andb_true_iff,allTests_iff,DecisionTime.any_ok.
  split.
  - intros [[e a]|[i [p h]]];split;[exact l| |exact l|];split;try exact g.
    + left. split;[apply Nat.eqb_eq;exact e|exact a].
    + destruct (proj1 (Bool.andb_true_iff _ _) h) as [z r].
      destruct (proj1 (DecisionTime.any_ok _ _) r) as [j [q t]].
      destruct (proj1 (Bool.andb_true_iff _ _) t) as [ne v].
      right. exists i,j. split.
      * apply Nat.eqb_neq,Bool.negb_true_iff. exact ne.
      * split;[apply check_gap|apply check_gap];assumption.
  - intros [_ [_ [[e a]|[i [j [ne [z r]]]]]]].
    + left. split;[apply Nat.eqb_eq;exact e|exact a].
    + right. exists i. split;[exact (proj1 z)|]. apply Bool.andb_true_iff.
      split;[apply check_gap;[exact (proj1 z)|exact z]|].
      apply DecisionTime.any_ok. exists j. split;[exact (proj1 r)|]. apply Bool.andb_true_iff.
      split;[apply Bool.negb_true_iff,Nat.eqb_neq;exact ne|apply check_gap;[exact (proj1 r)|exact r]].
Qed.

Definition exactBit k m (d:Menu) (s:Mark) x y :=
  allTests m (fun z => Bool.eqb (Slice k d s z) (PairMask x y z)).

Lemma exact_iff k m d s x y : exactBit k m d s x y=true <-> ExactRow k m d s x y.
Proof.
  unfold exactBit. rewrite allTests_iff. split;intros h z l;specialize (h z l).
  - apply Bool.eqb_true_iff. assumption.
  - apply Bool.eqb_true_iff. exact h.
Qed.

Definition clean k m (d:Menu) (s:Mark) :=
  allTests k (fun i => anyIndex m (fun x => d i x && s x)).

Lemma clean_iff k m d s (p:FullBatch k m d) :
    clean k m d s=true <-> MatchRows.Contains k m d s.
Proof.
  unfold clean. rewrite allTests_iff. rewrite (token_law _ _ _ _ p).
  split.
  - intros h i l. destruct (proj1 (DecisionTime.any_ok _ _) (h i l)) as [x [g z]].
    exists x. split;[exact g|]. apply Bool.andb_true_iff. exact z.
  - intros h i l. destruct (h i l) as [x [g z]]. apply DecisionTime.any_ok.
    exists x. split;[exact g|]. apply Bool.andb_true_iff. exact z.
Qed.

Definition placeOK k m d n (h:Menu) x y r :=
  match r with
  | 0 => negb (anyIndex n (fun z => exactBit k m d (h z) x y))
  | S z => lower z n && exactBit k m d (h z) x y
  end.

Definition Place k m d n (h:Menu) x y r :=
  match r with
  | 0 => ~exists z,z<n /\ ExactRow k m d (h z) x y
  | S z => z<n /\ ExactRow k m d (h z) x y
  end.

Lemma place_sound k m d n h x y r (p:placeOK k m d n h x y r=true) :
    Place k m d n h x y r.
Proof.
  destruct r as [|z].
  - intros [z [l e]]. cbn [placeOK] in p.
    assert (t:anyIndex n (fun i => exactBit k m d (h i) x y)=true).
    { apply DecisionTime.any_ok. exists z. split;[assumption|apply exact_iff;assumption]. }
    rewrite t in p. discriminate.
  - destruct (proj1 (Bool.andb_true_iff _ _) p) as [a b].
    split;[apply Nat.ltb_lt|apply exact_iff];assumption.
Qed.

Lemma place_positive k m d n h x y r (p:Place k m d n h x y r) :
    0<r <-> exists z,z<n /\ ExactRow k m d (h z) x y.
Proof.
  destruct r as [|z].
  - split;[intro;lia|intro v;exfalso;exact (p v)].
  - split;[intro;exists z;exact p|intro;lia].
Qed.

Definition certCells k m d n h (ref:Menu) (atRow:nat -> View) :=
  allTests m (fun x => allTests m (fun y => Bool.eqb (ref x y) (needed k d x y) &&
      (negb (ref x y) || placeOK k m d n h x y (atRow x y)))).
Definition complete m (ref:Menu) (atRow:nat -> View) :=
  allTests m (fun x => allTests m (fun y => negb (ref x y) || lower 0 (atRow x y))).
Definition Cells k m d n h (ref:Menu) (atRow:nat -> View) :=
  forall x,x<m -> forall y,y<m -> (ref x y=true <-> RowToken k m d x y) /\
    (ref x y=true -> Place k m d n h x y (atRow x y)).

Theorem cells k m d n h ref atRow (cert:certCells k m d n h ref atRow=true) :
    Cells k m d n h ref atRow.
Proof.
  intros x l y g.
  pose proof (proj1 (allTests_iff _ _) (proj1 (allTests_iff _ _) cert x l) y g) as a.
  destruct (proj1 (Bool.andb_true_iff _ _) a) as [bits witness].
  assert (same:ref x y=needed k d x y) by (apply Bool.eqb_true_iff;exact bits).
  split;[rewrite same;apply needed_iff;assumption|].
  intro yes. apply place_sound. rewrite yes in witness. exact witness.
Qed.

Theorem covered k m d n h ref atRow (a:Cells k m d n h ref atRow) :
    CoversAll n m h k d <-> complete m ref atRow=true.
Proof.
  split.
  - intro cover. apply allTests_iff. intros x l. apply allTests_iff. intros y g.
    destruct (ref x y) eqn:yes;[|reflexivity].
    destruct (a x l y g) as [r t].
    assert (p:0<atRow x y)
      by exact (proj2 (place_positive _ _ _ _ _ _ _ _ (t yes)) (cover x y (proj1 r yes))).
    change (lower 0 (atRow x y)=true). apply Nat.ltb_lt. assumption.
  - intros enough x y token.
    destruct (a x (proj1 token) y (proj1 (proj2 token))) as [need whereAt].
    pose proof (proj2 need token) as yes.
    pose proof (proj1 (allTests_iff _ _) (proj1 (allTests_iff _ _) enough x (proj1 token)) y (proj1 (proj2 token))) as w.
    cbv beta zeta in w. rewrite yes in w. apply (proj1 (place_positive _ _ _ _ _ _ _ _ (whereAt yes))).
    apply Nat.ltb_lt. exact w.
Qed.

Definition Report k m d n h (bad:Mark) floor supplied clear ok :=
  PairCount k=floor /\
  (forall z,z<n -> (bad z=false <-> MatchRows.Contains k m d (h z))) /\
  (CoversAll n m h k d <-> supplied=true) /\ (NoStrays n m h k d <-> clear=true) /\
  (Narrowed n m h k d <-> ok=true) /\ (supplied=true -> floor<=n).

Theorem report k m d n h ref atRow (p:FullBatch k m d) (a:Cells k m d n h ref atRow)
    (bad:Mark) floor supplied clear ok
    (cost:PairCount k=floor)
    (defects:allTests n (fun z => Bool.eqb (bad z) (negb (clean k m d (h z))))=true)
    (s:complete m ref atRow=supplied) (c:allTests n (fun z => negb (bad z))=clear)
    (v:(supplied && clear)=ok) :
    Report k m d n h bad floor supplied clear ok.
Proof.
  assert (each:forall z,z<n -> (bad z=false <-> MatchRows.Contains k m d (h z))).
  { intros z l.
    assert (e:bad z=negb (clean k m d (h z)))
      by (apply Bool.eqb_true_iff;exact (proj1 (allTests_iff _ _) defects z l)).
    rewrite e,<- (clean_iff _ _ _ _ p),Bool.negb_false_iff. reflexivity. }
  assert (supply:CoversAll n m h k d <-> supplied=true).
  { rewrite <-s. exact (covered _ _ _ _ _ _ _ a). }
  assert (good:NoStrays n m h k d <-> clear=true).
  { rewrite <-c,allTests_iff. split.
    - intros all z l. apply Bool.negb_true_iff. exact (proj2 (each z l) (all z l)).
    - intros all z l. apply (proj1 (each z l)). apply Bool.negb_true_iff. exact (all z l). }
  split;[assumption|]. split;[assumption|]. split;[assumption|]. split;[assumption|]. split.
  - rewrite (rows_law _ _ _ _ _ p). unfold both. rewrite <-v,Bool.andb_true_iff,supply,good. reflexivity.
  - intro y. rewrite <-cost. exact (lower_law _ _ _ _ _ p (proj2 supply y)).
Qed.

Definition lines0 (i x : nat) : bool := nth x (nth i [[true;true;true;true;false;false];[true;true;true;false;true;false];[true;false;false;true;true;false]] []) false.
Definition rows0 (i x : nat) : bool := nth x (nth i [[true;false;false;false;false;true];[false;true;false;true;false;false];[false;false;true;true;false;true];[false;true;false;false;true;false];[false;false;true;false;true;true];[false;false;false;true;true;false];[false;true;false;true;false;true];[true;true;true;true;true;true]] []) false.
Definition required0 (i x : nat) : bool := nth x (nth i [[true;false;false;false;false;false];[false;false;false;true;true;false];[false;false;false;true;true;false];[false;true;true;false;true;false];[false;true;true;true;false;false];[false;false;false;false;false;false]] []) false.
Definition found0 (i x : nat) : nat := nth x (nth i [[1;0;0;0;0;0];[0;0;0;2;4;0];[0;0;0;3;5;0];[0;2;3;0;6;0];[0;4;5;6;0;0];[0;0;0;0;0;0]] []) 0.
Definition conflicts0 (i : nat) : bool := nth i [false;false;false;false;false;false;false;false] false.
Theorem frame_0 : FullBatch 3 6 lines0.
Proof. exact (frame 3 6 lines0 eq_refl eq_refl). Qed.
Theorem cells_0 : Cells 3 6 lines0 8 rows0 required0 found0.
Proof. exact (cells 3 6 lines0 8 rows0 required0 found0 eq_refl). Qed.
Theorem report_0 : Report 3 6 lines0 8 rows0 conflicts0 3 true true true.
Proof. exact (report 3 6 lines0 8 rows0 required0 found0 frame_0 cells_0 conflicts0 3 true true true eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Definition lines1 (i x : nat) : bool := nth x (nth i [[true;true;true;true;false;false];[true;true;true;false;true;false];[true;false;false;true;true;false]] []) false.
Definition rows1 (i x : nat) : bool := nth x (nth i [[true;false;false;false;false;true];[false;true;false;true;false;false];[false;false;true;true;false;true];[false;true;false;false;true;false];[false;true;false;false;true;false];[false;false;false;true;true;false];[false;true;false;true;false;true];[true;true;true;true;true;true]] []) false.
Definition required1 (i x : nat) : bool := nth x (nth i [[true;false;false;false;false;false];[false;false;false;true;true;false];[false;false;false;true;true;false];[false;true;true;false;true;false];[false;true;true;true;false;false];[false;false;false;false;false;false]] []) false.
Definition found1 (i x : nat) : nat := nth x (nth i [[1;0;0;0;0;0];[0;0;0;2;4;0];[0;0;0;3;0;0];[0;2;3;0;6;0];[0;4;0;6;0;0];[0;0;0;0;0;0]] []) 0.
Definition conflicts1 (i : nat) : bool := nth i [false;false;false;false;false;false;false;false] false.
Theorem frame_1 : FullBatch 3 6 lines1.
Proof. exact (frame 3 6 lines1 eq_refl eq_refl). Qed.
Theorem cells_1 : Cells 3 6 lines1 8 rows1 required1 found1.
Proof. exact (cells 3 6 lines1 8 rows1 required1 found1 eq_refl). Qed.
Theorem report_1 : Report 3 6 lines1 8 rows1 conflicts1 3 false true false.
Proof. exact (report 3 6 lines1 8 rows1 required1 found1 frame_1 cells_1 conflicts1 3 false true false eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Definition lines2 (i x : nat) : bool := nth x (nth i [[true;true;true;true;false;false];[true;true;true;false;true;false];[true;false;false;true;true;false]] []) false.
Definition rows2 (i x : nat) : bool := nth x (nth i [[true;false;false;false;false;true];[false;true;false;true;false;false];[false;false;true;true;false;true];[false;true;false;false;true;false];[false;false;true;false;true;true];[false;false;false;true;true;false];[false;true;false;true;false;true];[true;true;true;true;true;true];[false;true;false;false;false;false]] []) false.
Definition required2 (i x : nat) : bool := nth x (nth i [[true;false;false;false;false;false];[false;false;false;true;true;false];[false;false;false;true;true;false];[false;true;true;false;true;false];[false;true;true;true;false;false];[false;false;false;false;false;false]] []) false.
Definition found2 (i x : nat) : nat := nth x (nth i [[1;0;0;0;0;0];[0;0;0;2;4;0];[0;0;0;3;5;0];[0;2;3;0;6;0];[0;4;5;6;0;0];[0;0;0;0;0;0]] []) 0.
Definition conflicts2 (i : nat) : bool := nth i [false;false;false;false;false;false;false;false;true] false.
Theorem frame_2 : FullBatch 3 6 lines2.
Proof. exact (frame 3 6 lines2 eq_refl eq_refl). Qed.
Theorem cells_2 : Cells 3 6 lines2 9 rows2 required2 found2.
Proof. exact (cells 3 6 lines2 9 rows2 required2 found2 eq_refl). Qed.
Theorem report_2 : Report 3 6 lines2 9 rows2 conflicts2 3 true false false.
Proof. exact (report 3 6 lines2 9 rows2 required2 found2 frame_2 cells_2 conflicts2 3 true false false eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Definition lines3 (i x : nat) : bool := nth x (nth i [[true;true;true;true;false;false];[true;true;true;false;true;false];[true;false;false;true;true;false]] []) false.
Definition rows3 (i x : nat) : bool := nth x (nth i [[true;false;false;false;false;true];[false;true;false;true;false;false];[false;false;true;true;false;true];[false;true;false;false;true;false];[false;true;false;false;false;false];[false;false;false;true;true;false];[false;true;false;true;false;true];[true;true;true;true;true;true]] []) false.
Definition required3 (i x : nat) : bool := nth x (nth i [[true;false;false;false;false;false];[false;false;false;true;true;false];[false;false;false;true;true;false];[false;true;true;false;true;false];[false;true;true;true;false;false];[false;false;false;false;false;false]] []) false.
Definition found3 (i x : nat) : nat := nth x (nth i [[1;0;0;0;0;0];[0;0;0;2;4;0];[0;0;0;3;0;0];[0;2;3;0;6;0];[0;4;0;6;0;0];[0;0;0;0;0;0]] []) 0.
Definition conflicts3 (i : nat) : bool := nth i [false;false;false;false;true;false;false;false] false.
Theorem frame_3 : FullBatch 3 6 lines3.
Proof. exact (frame 3 6 lines3 eq_refl eq_refl). Qed.
Theorem cells_3 : Cells 3 6 lines3 8 rows3 required3 found3.
Proof. exact (cells 3 6 lines3 8 rows3 required3 found3 eq_refl). Qed.
Theorem report_3 : Report 3 6 lines3 8 rows3 conflicts3 3 false false false.
Proof. exact (report 3 6 lines3 8 rows3 required3 found3 frame_3 cells_3 conflicts3 3 false false false eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Definition lines4 (i x : nat) : bool := nth x (nth i [[true;false];[false;true]] []) false.
Definition rows4 (i x : nat) : bool := nth x (nth i [[true;true]] []) false.
Definition required4 (i x : nat) : bool := nth x (nth i [[false;true];[true;false]] []) false.
Definition found4 (i x : nat) : nat := nth x (nth i [[0;1];[1;0]] []) 0.
Definition conflicts4 (i : nat) : bool := nth i [false] false.
Theorem frame_4 : FullBatch 2 2 lines4.
Proof. exact (frame 2 2 lines4 eq_refl eq_refl). Qed.
Theorem cells_4 : Cells 2 2 lines4 1 rows4 required4 found4.
Proof. exact (cells 2 2 lines4 1 rows4 required4 found4 eq_refl). Qed.
Theorem report_4 : Report 2 2 lines4 1 rows4 conflicts4 1 true true true.
Proof. exact (report 2 2 lines4 1 rows4 required4 found4 frame_4 cells_4 conflicts4 1 true true true eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Definition lines5 (i x : nat) : bool := nth x (nth i [[true;false];[false;true]] []) false.
Definition rows5 (i x : nat) : bool := nth x (nth i [] []) false.
Definition required5 (i x : nat) : bool := nth x (nth i [[false;true];[true;false]] []) false.
Definition found5 (i x : nat) : nat := nth x (nth i [[0;0];[0;0]] []) 0.
Definition conflicts5 (i : nat) : bool := nth i [] false.
Theorem frame_5 : FullBatch 2 2 lines5.
Proof. exact (frame 2 2 lines5 eq_refl eq_refl). Qed.
Theorem cells_5 : Cells 2 2 lines5 0 rows5 required5 found5.
Proof. exact (cells 2 2 lines5 0 rows5 required5 found5 eq_refl). Qed.
Theorem report_5 : Report 2 2 lines5 0 rows5 conflicts5 1 false true false.
Proof. exact (report 2 2 lines5 0 rows5 required5 found5 frame_5 cells_5 conflicts5 1 false true false eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Definition lines6 (i x : nat) : bool := nth x (nth i [[false;true];[true;false]] []) false.
Definition rows6 (i x : nat) : bool := nth x (nth i [[false;false]] []) false.
Definition required6 (i x : nat) : bool := nth x (nth i [[false;true];[true;false]] []) false.
Definition found6 (i x : nat) : nat := nth x (nth i [[0;0];[0;0]] []) 0.
Definition conflicts6 (i : nat) : bool := nth i [true] false.
Theorem frame_6 : FullBatch 2 2 lines6.
Proof. exact (frame 2 2 lines6 eq_refl eq_refl). Qed.
Theorem cells_6 : Cells 2 2 lines6 1 rows6 required6 found6.
Proof. exact (cells 2 2 lines6 1 rows6 required6 found6 eq_refl). Qed.
Theorem report_6 : Report 2 2 lines6 1 rows6 conflicts6 1 false false false.
Proof. exact (report 2 2 lines6 1 rows6 required6 found6 frame_6 cells_6 conflicts6 1 false false false eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Definition lines7 (i x : nat) : bool := nth x (nth i [[true;true;false];[true;false;true];[false;true;true]] []) false.
Definition rows7 (i x : nat) : bool := nth x (nth i [[true;true;false];[true;false;true];[false;true;true];[true;true;true]] []) false.
Definition required7 (i x : nat) : bool := nth x (nth i [[false;true;true];[true;false;true];[true;true;false]] []) false.
Definition found7 (i x : nat) : nat := nth x (nth i [[0;1;2];[1;0;3];[2;3;0]] []) 0.
Definition conflicts7 (i : nat) : bool := nth i [false;false;false;false] false.
Theorem frame_7 : FullBatch 3 3 lines7.
Proof. exact (frame 3 3 lines7 eq_refl eq_refl). Qed.
Theorem cells_7 : Cells 3 3 lines7 4 rows7 required7 found7.
Proof. exact (cells 3 3 lines7 4 rows7 required7 found7 eq_refl). Qed.
Theorem report_7 : Report 3 3 lines7 4 rows7 conflicts7 3 true true true.
Proof. exact (report 3 3 lines7 4 rows7 required7 found7 frame_7 cells_7 conflicts7 3 true true true eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Definition lines8 (i x : nat) : bool := nth x (nth i [[true;true;false];[true;false;true];[false;true;true]] []) false.
Definition rows8 (i x : nat) : bool := nth x (nth i [[true;true;false];[true;false;true];[false;true;true];[true;false;false]] []) false.
Definition required8 (i x : nat) : bool := nth x (nth i [[false;true;true];[true;false;true];[true;true;false]] []) false.
Definition found8 (i x : nat) : nat := nth x (nth i [[0;1;2];[1;0;3];[2;3;0]] []) 0.
Definition conflicts8 (i : nat) : bool := nth i [false;false;false;true] false.
Theorem frame_8 : FullBatch 3 3 lines8.
Proof. exact (frame 3 3 lines8 eq_refl eq_refl). Qed.
Theorem cells_8 : Cells 3 3 lines8 4 rows8 required8 found8.
Proof. exact (cells 3 3 lines8 4 rows8 required8 found8 eq_refl). Qed.
Theorem report_8 : Report 3 3 lines8 4 rows8 conflicts8 3 true false false.
Proof. exact (report 3 3 lines8 4 rows8 required8 found8 frame_8 cells_8 conflicts8 3 true false false eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Definition lines9 (i x : nat) : bool := nth x (nth i [[true;true;false;false];[true;false;true;true]] []) false.
Definition rows9 (i x : nat) : bool := nth x (nth i [[true;false;false;false];[false;true;true;false];[false;true;false;true]] []) false.
Definition required9 (i x : nat) : bool := nth x (nth i [[true;false;false;false];[false;false;true;true];[false;true;false;false];[false;true;false;false]] []) false.
Definition found9 (i x : nat) : nat := nth x (nth i [[1;0;0;0];[0;0;2;3];[0;2;0;0];[0;3;0;0]] []) 0.
Definition conflicts9 (i : nat) : bool := nth i [false;false;false] false.
Theorem frame_9 : FullBatch 2 4 lines9.
Proof. exact (frame 2 4 lines9 eq_refl eq_refl). Qed.
Theorem cells_9 : Cells 2 4 lines9 3 rows9 required9 found9.
Proof. exact (cells 2 4 lines9 3 rows9 required9 found9 eq_refl). Qed.
Theorem report_9 : Report 2 4 lines9 3 rows9 conflicts9 1 true true true.
Proof. exact (report 2 4 lines9 3 rows9 required9 found9 frame_9 cells_9 conflicts9 1 true true true eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Definition lines10 (i x : nat) : bool := nth x (nth i [[true;true;false;false];[true;false;true;true]] []) false.
Definition rows10 (i x : nat) : bool := nth x (nth i [[false;true;true;false];[false;true;false;true];[true;true;true;false];[true;true;false;true]] []) false.
Definition required10 (i x : nat) : bool := nth x (nth i [[true;false;false;false];[false;false;true;true];[false;true;false;false];[false;true;false;false]] []) false.
Definition found10 (i x : nat) : nat := nth x (nth i [[0;0;0;0];[0;0;1;2];[0;1;0;0];[0;2;0;0]] []) 0.
Definition conflicts10 (i : nat) : bool := nth i [false;false;false;false] false.
Theorem frame_10 : FullBatch 2 4 lines10.
Proof. exact (frame 2 4 lines10 eq_refl eq_refl). Qed.
Theorem cells_10 : Cells 2 4 lines10 4 rows10 required10 found10.
Proof. exact (cells 2 4 lines10 4 rows10 required10 found10 eq_refl). Qed.
Theorem report_10 : Report 2 4 lines10 4 rows10 conflicts10 1 false true false.
Proof. exact (report 2 4 lines10 4 rows10 required10 found10 frame_10 cells_10 conflicts10 1 false true false eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Definition lines11 (i x : nat) : bool := nth x (nth i [[true;true;true;false];[true;true;false;true];[true;false;true;true];[false;true;true;true]] []) false.
Definition rows11 (i x : nat) : bool := nth x (nth i [[true;true;false;false];[true;false;true;false];[false;true;true;false];[true;false;false;true];[false;true;false;true];[false;false;true;true]] []) false.
Definition required11 (i x : nat) : bool := nth x (nth i [[false;true;true;true];[true;false;true;true];[true;true;false;true];[true;true;true;false]] []) false.
Definition found11 (i x : nat) : nat := nth x (nth i [[0;1;2;4];[1;0;3;5];[2;3;0;6];[4;5;6;0]] []) 0.
Definition conflicts11 (i : nat) : bool := nth i [false;false;false;false;false;false] false.
Theorem frame_11 : FullBatch 4 4 lines11.
Proof. exact (frame 4 4 lines11 eq_refl eq_refl). Qed.
Theorem cells_11 : Cells 4 4 lines11 6 rows11 required11 found11.
Proof. exact (cells 4 4 lines11 6 rows11 required11 found11 eq_refl). Qed.
Theorem report_11 : Report 4 4 lines11 6 rows11 conflicts11 6 true true true.
Proof. exact (report 4 4 lines11 6 rows11 required11 found11 frame_11 cells_11 conflicts11 6 true true true eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
