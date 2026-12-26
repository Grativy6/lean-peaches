From Stdlib Require Import Arith Bool Lia List.
Import ListNotations.
Require Import RunNames LineItems EveryQuote DecisionTime AllPairs BeforeGroups RuleBook SameScore Overcount.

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

Fixpoint cube (n:nat) (p:Mark -> bool) : bool :=
  match n with
  | 0 => p (fun _ => false)
  | S x => cube x (fun s => p (fun i => if i=?x then false else s i) &&
      p (fun i => if i=?x then true else s i))
  end.

Lemma cube_ok n p (all:cube n p=true) s :
    exists u,(forall i,i<n -> s i=u i) /\ p u=true.
Proof.
  revert p all. induction n as [|n ih];intros p all.
  - exists (fun _ => false). split;[intros;lia|exact all].
  - cbn [cube] in all. destruct (ih _ all) as [u [e y]].
    exists (fun i => if i=?n then s n else u i). split.
    + intros i hi. destruct (Nat.eqb_spec i n) as [->|a];[reflexivity|]. apply e. lia.
    + apply Bool.andb_true_iff in y. destruct (s n);[exact (proj2 y)|exact (proj1 y)].
Qed.


Definition hit n m (d:Menu) (s:Mark) :=
  allTests n (fun i => oneTest m (fun j => d i j && s j)).
Definition core n m d s :=
  hit n m d s && allTests m (fun j => negb (s j) || negb (hit n m d (Erase s j))).

Lemma any_hit m p i (l:i<m) (h:p i=true) : oneTest m p=true.
Proof.
  induction m as [|m ih];[lia|]. cbn [oneTest]. apply Bool.orb_true_iff.
  destruct (Nat.eq_dec i m) as [e|ne];[right;now subst i|left;apply ih;lia].
Qed.

Lemma hit_iff n m d s : hit n m d s=true <-> Meets n m d s.
Proof.
  unfold hit. rewrite allTests_iff. split.
  - intros x i l. destruct (oneTest_sound _ _ (x i l)) as [j [h v]].
    exists j. split;[exact h|exact (proj1 (Bool.andb_true_iff _ _) v)].
  - intros x i l. destruct (x i l) as [j [h v]].
    apply (any_hit _ _ j h). apply Bool.andb_true_iff. exact v.
Qed.

Lemma core_ok n m d s (v:core n m d s=true) : Minimal n m d s.
Proof.
  unfold core in v. rewrite Bool.andb_true_iff,allTests_iff,hit_iff in v.
  destruct v as [yes all]. apply Overcount.delete_law. split;[exact yes|].
  intros j l on small. specialize (all j l). rewrite on,(proj2 (hit_iff _ _ _ _) small) in all. discriminate.
Qed.

Definition exactMark m (s u:Mark) := allTests m (fun i => Bool.eqb (s i) (u i)).
Lemma exact_mark m s u : exactMark m s u=true <-> EqualOn m s u.
Proof.
  unfold exactMark. rewrite allTests_iff. split.
  - intros e j l. apply Bool.eqb_prop. exact (e _ l).
  - intros e j l. rewrite (e j l). destruct (u j);reflexivity.
Qed.

Definition okRows n m d k (b:Menu) (c:View) :=
  allTests k (fun i => core n m d (b i) &&
   (sameN (Volume n m (Narrow d (b i))) (c i) &&
    allTests k (fun l => sameN i l || negb (exactMark m (b i) (b l))))) &&
  cube m (fun s => negb (core n m d s) || oneTest k (fun i => exactMark m (b i) s)).

Definition catalog k m (b:Menu) i s := i<k /\ EqualOn m (b i) s.
Definition ReceiptRows n m d k b c :=
  (forall i,i<k -> Minimal n m d (b i) /\ Replica n m d (b i) (c i)) /\
   Indexed m k (Minimal n m d) (catalog k m b).

Lemma core_true n m d s (v:Minimal n m d s) : core n m d s=true.
Proof.
  destruct (proj1 (Overcount.delete_law _ _ _ _) v) as [a h].
  unfold core. rewrite Bool.andb_true_iff,allTests_iff,hit_iff. split;[exact a|].
  intros j l. destruct (s j) eqn:e;[|reflexivity].
  specialize (h j l e). destruct (hit n m d (Erase s j)) eqn:z;[|reflexivity].
  exfalso. exact (h (proj1 (hit_iff _ _ _ _) z)).
Qed.

Theorem checkRows n m d k b c (ok:okRows n m d k b c=true) : ReceiptRows n m d k b c.
Proof.
  unfold okRows in ok. apply Bool.andb_true_iff in ok. destruct ok as [every all].
  rewrite allTests_iff in every.
  assert (rule:forall i,i<k -> Minimal n m d (b i)).
  { intros i l. apply core_ok. exact (proj1 (proj1 (Bool.andb_true_iff _ _) (every i l))). }
  split.
  - intros i l. specialize (every i l). rewrite !Bool.andb_true_iff in every.
    destruct every as [_ [e _]]. apply Nat.eqb_eq in e. rewrite <- e.
    split;[exact (rule i l)|apply multiplicity_law;exact (rule i l)].
  - split.
    + intros i s [l e]. split;[exact l|exact (Overcount.transport _ _ _ _ _ (rule i l) e)].
    + split.
      * intros i l. exists (b i). split;[exact l|]. intros j hj. reflexivity.
      * split.
        -- intros s h. destruct (cube_ok _ _ all s) as [v [e test]].
           pose proof (core_true _ _ _ _ (Overcount.transport _ _ _ _ _ h e)) as yes.
           rewrite yes in test. cbn [negb orb] in test.
           destruct (oneTest_sound _ _ test) as [i [l z]].
           exists i. split;[exact l|]. intros j lj. exact (eq_trans (proj1 (exact_mark _ _ _) z j lj) (eq_sym (e j lj))).
        -- intros x y s u [l e] [p f]. split.
           ++ intro same. unfold eqN in same. subst y.
              intros j hj. exact (eq_trans (eq_sym (e _ hj)) (f _ hj)).
           ++ intro eq.
              assert (test:exactMark m (b x) (b y)=true).
              { apply exact_mark. intros j hj. exact (eq_trans (e _ hj) (eq_trans (eq _ hj) (eq_sym (f _ hj)))). }
              specialize (every x l). rewrite !Bool.andb_true_iff,allTests_iff in every.
              destruct every as [_ [_ check]]. specialize (check y p). rewrite test in check.
              rewrite Bool.orb_false_r in check. apply Nat.eqb_eq. exact check.
Qed.

Definition Audit n m d k b c total again extra :=
  Volume n m d=total /\ ReceiptRows n m d k b c /\
    (forall q,Lists m q (Minimal n m d) <-> k<=q) /\
    (ProductExact n m d <-> total=k) /\ sumN k c=k+again /\ total=sumN k c+extra.

Theorem account n m d k b c (book:ReceiptRows n m d k b c) total again extra
    (cost:Volume n m d=total) (repeats:sumN k c=k+again) (rest:total=sumN k c+extra) :
    Audit n m d k b c total again extra.
Proof.
  pose (law:=fun q => space_law _ _ _ _ q (proj2 book)).
  split;[exact cost|]. split;[exact book|]. split;[exact law|]. split;[|split;assumption].
  split.
  - intro price. pose proof (proj1 (price k) (proj2 (law _) (Nat.le_refl _))) as x.
    unfold leN in x. lia.
  - intros e q. rewrite cost,e. exact (law q).
Qed.

Definition pathOK n m (d:Menu) (w:View) s :=
  allTests n (fun i => lower (w i) m && d i (w i)) && exactMark m (Names n w) s.
Theorem decoded n m d w s z (valid:pathOK n m d w s=true) (serial:Serial n m d w=z) :
    Produces n m d s w /\ Serial n m d w=z.
Proof.
  destruct (proj1 (Bool.andb_true_iff _ _) valid) as [all on].
  split;[|exact serial]. split;[|exact (proj1 (exact_mark _ _ _) on)].
  intros i l. destruct (proj1 (Bool.andb_true_iff _ _) (proj1 (allTests_iff _ _) all i l)) as [h y].
  split;[apply Nat.ltb_lt;exact h|exact y].
Qed.

Definition Overlap n m d s u (z y:nat) (again:bool) :=
  z<>y /\ Sub m u s /\ Saves n m d /\
    (if again then EqualOn m s u else ~Minimal n m d s).

Theorem comparePaths n m d w v s u z y
    (a:Produces n m d s w /\ Serial n m d w=z)
    (b:Produces n m d u v /\ Serial n m d v=y)
    again (diff:sameN z y=false) (inc:FitsInside m u s=true)
    (matchFlag:exactMark m s u=again) : Overlap n m d s u z y again.
Proof.
  assert (ne:z<>y) by (apply Nat.eqb_neq;exact diff).
  pose proof (proj1 (inside_law _ _ _) inc) as sub.
  destruct a as [[vw ew] wz]. destruct b as [[vv ev] vy].
  assert (r:Redundant n m d w v).
  { split;[exact vw|]. split;[exact vv|]. split.
    - unfold neN. rewrite wz,vy. exact ne.
    - intros j l on. exact (eq_trans (ew j l) (sub _ l (eq_trans (eq_sym (ev j l)) on))). }
  split;[exact ne|]. split;[exact sub|]. split.
  - apply (proj2 (save_law _ _ _)). exists w,v. exact r.
  - destruct again;[exact (proj1 (exact_mark _ _ _) matchFlag)|].
    intro small. assert (hit:Meets n m d u).
    { intros i li. destruct (union_law _ _ _ _ vv i li) as [j [l [has on]]].
      exists j. split;[exact l|]. split;[exact has|exact (eq_trans (eq_sym (ev _ l)) on)]. }
    pose proof (proj2 small u hit sub) as eq.
    assert (yes:exactMark m s u=true).
    { apply exact_mark. intros j l. exact (eq_sym (eq j l)). }
    congruence.
Qed.

Definition SeparateLines n m d k b :=
  forall w,Choices n m d w ->
  (Minimal n m d (Names n w) <->
   exists i,i<k /\ Produces n m d (b i) w /\ forall j,j<k -> Produces n m d (b j) w -> i=j).

Theorem partition n m d k b c (book:ReceiptRows n m d k b c) : SeparateLines n m d k b.
Proof.
  intros w choices. destruct book as [laws [_ [_ [cover ids]]]]. split.
  - intro small. destruct (cover _ small) as [i [h eq]].
    exists i. split;[exact h|]. split.
    + split;[exact choices|]. intros j l. exact (eq_sym (eq j l)).
    + intros j l p. apply (proj2 (ids i j (Names n w) (Names n w) (conj h eq)
        (conj l (fun z t => eq_sym (proj2 p z t))))).
      intros a ha. reflexivity.
  - intros [i [h [p _]]].
    exact (Overcount.transport _ _ _ _ _ (proj1 (laws _ h)) (fun j l => eq_sym (proj2 p j l))).
Qed.

Definition raw0 (i x : nat) : bool := nth x (nth i [[true;true;false;false;true];[false;false;true;true;false];[false;true;true;false;true];[false;false;false;true;true]] []) false.
Definition lines0 (i x : nat) : bool := nth x (nth i [[false;true;false;true;false];[true;false;true;true;false];[false;false;true;false;true];[false;false;false;true;true]] []) false.
Definition copies0 (i : nat) : nat := nth i [1;2;2;2] 0.
Theorem list_0 : ReceiptRows 4 5 raw0 4 lines0 copies0.
Proof. exact (checkRows 4 5 raw0 4 lines0 copies0 ltac:(vm_compute;reflexivity)). Qed.
Theorem cost_0 : Audit 4 5 raw0 4 lines0 copies0 36 3 29.
Proof. exact (account 4 5 raw0 4 lines0 copies0 list_0 36 3 29 eq_refl eq_refl eq_refl). Qed.
Theorem ledger_0 : SeparateLines 4 5 raw0 4 lines0.
Proof. exact (partition 4 5 raw0 4 lines0 copies0 list_0). Qed.
Definition path0_0 (i : nat) : nat := nth i [0;2;1;3] 0.
Definition group0_0 (i : nat) : bool := nth i [true;true;true;true;false] false.
Theorem route_0_0 : Produces 4 5 raw0 group0_0 path0_0 /\ Serial 4 5 raw0 path0_0=0.
Proof. exact (decoded 4 5 raw0 path0_0 group0_0 0 eq_refl eq_refl). Qed.
Definition path0_1 (i : nat) : nat := nth i [1;2;1;3] 0.
Definition group0_1 (i : nat) : bool := nth i [false;true;true;true;false] false.
Theorem route_0_1 : Produces 4 5 raw0 group0_1 path0_1 /\ Serial 4 5 raw0 path0_1=12.
Proof. exact (decoded 4 5 raw0 path0_1 group0_1 12 eq_refl eq_refl). Qed.
Definition path0_2 (i : nat) : nat := nth i [4;2;4;4] 0.
Definition group0_2 (i : nat) : bool := nth i [false;false;true;false;true] false.
Theorem route_0_2 : Produces 4 5 raw0 group0_2 path0_2 /\ Serial 4 5 raw0 path0_2=29.
Proof. exact (decoded 4 5 raw0 path0_2 group0_2 29 eq_refl eq_refl). Qed.
Definition path0_3 (i : nat) : nat := nth i [4;2;2;4] 0.
Definition group0_3 (i : nat) : bool := nth i [false;false;true;false;true] false.
Theorem route_0_3 : Produces 4 5 raw0 group0_3 path0_3 /\ Serial 4 5 raw0 path0_3=27.
Proof. exact (decoded 4 5 raw0 path0_3 group0_3 27 eq_refl eq_refl). Qed.
Theorem witness_0_0 : Overlap 4 5 raw0 group0_0 group0_1 0 12 false.
Proof. exact (comparePaths 4 5 raw0 path0_0 path0_1 group0_0 group0_1 0 12 route_0_0 route_0_1 false eq_refl eq_refl eq_refl). Qed.
Theorem witness_0_1 : Overlap 4 5 raw0 group0_2 group0_3 29 27 true.
Proof. exact (comparePaths 4 5 raw0 path0_2 path0_3 group0_2 group0_3 29 27 route_0_2 route_0_3 true eq_refl eq_refl eq_refl). Qed.

Definition raw1 (i x : nat) : bool := nth x (nth i [[false;true;true;true;false];[true;false;false;false;true];[false;true;true;false;true];[false;false;false;true;true]] []) false.
Definition lines1 (i x : nat) : bool := nth x (nth i [[true;true;false;true;false];[true;false;true;true;false];[false;true;false;false;true];[false;false;true;false;true];[false;false;false;true;true]] []) false.
Definition copies1 (i : nat) : nat := nth i [2;2;2;2;2] 0.
Theorem list_1 : ReceiptRows 4 5 raw1 5 lines1 copies1.
Proof. exact (checkRows 4 5 raw1 5 lines1 copies1 ltac:(vm_compute;reflexivity)). Qed.
Theorem cost_1 : Audit 4 5 raw1 5 lines1 copies1 36 5 26.
Proof. exact (account 4 5 raw1 5 lines1 copies1 list_1 36 5 26 eq_refl eq_refl eq_refl). Qed.
Theorem ledger_1 : SeparateLines 4 5 raw1 5 lines1.
Proof. exact (partition 4 5 raw1 5 lines1 copies1 list_1). Qed.
Definition path1_0 (i : nat) : nat := nth i [2;0;1;3] 0.
Definition group1_0 (i : nat) : bool := nth i [true;true;true;true;false] false.
Theorem route_1_0 : Produces 4 5 raw1 group1_0 path1_0 /\ Serial 4 5 raw1 path1_0=12.
Proof. exact (decoded 4 5 raw1 path1_0 group1_0 12 eq_refl eq_refl). Qed.
Definition path1_1 (i : nat) : nat := nth i [1;0;1;3] 0.
Definition group1_1 (i : nat) : bool := nth i [true;true;false;true;false] false.
Theorem route_1_1 : Produces 4 5 raw1 group1_1 path1_1 /\ Serial 4 5 raw1 path1_1=0.
Proof. exact (decoded 4 5 raw1 path1_1 group1_1 0 eq_refl eq_refl). Qed.
Theorem witness_1_0 : Overlap 4 5 raw1 group1_0 group1_1 12 0 false.
Proof. exact (comparePaths 4 5 raw1 path1_0 path1_1 group1_0 group1_1 12 0 route_1_0 route_1_1 false eq_refl eq_refl eq_refl). Qed.

Definition raw2 (i x : nat) : bool := nth x (nth i [[true;false];[true;false]] []) false.
Definition lines2 (i x : nat) : bool := nth x (nth i [[true;false]] []) false.
Definition copies2 (i : nat) : nat := nth i [1] 0.
Theorem list_2 : ReceiptRows 2 2 raw2 1 lines2 copies2.
Proof. exact (checkRows 2 2 raw2 1 lines2 copies2 ltac:(vm_compute;reflexivity)). Qed.
Theorem cost_2 : Audit 2 2 raw2 1 lines2 copies2 1 0 0.
Proof. exact (account 2 2 raw2 1 lines2 copies2 list_2 1 0 0 eq_refl eq_refl eq_refl). Qed.
Theorem ledger_2 : SeparateLines 2 2 raw2 1 lines2.
Proof. exact (partition 2 2 raw2 1 lines2 copies2 list_2). Qed.
Definition path2_0 (i : nat) : nat := nth i [0;0] 0.
Definition group2_0 (i : nat) : bool := nth i [true;false] false.
Theorem route_2_0 : Produces 2 2 raw2 group2_0 path2_0 /\ Serial 2 2 raw2 path2_0=0.
Proof. exact (decoded 2 2 raw2 path2_0 group2_0 0 eq_refl eq_refl). Qed.

Definition raw3 (i x : nat) : bool := nth x (nth i [[true;true];[true;false]] []) false.
Definition lines3 (i x : nat) : bool := nth x (nth i [[true;false]] []) false.
Definition copies3 (i : nat) : nat := nth i [1] 0.
Theorem list_3 : ReceiptRows 2 2 raw3 1 lines3 copies3.
Proof. exact (checkRows 2 2 raw3 1 lines3 copies3 ltac:(vm_compute;reflexivity)). Qed.
Theorem cost_3 : Audit 2 2 raw3 1 lines3 copies3 2 0 1.
Proof. exact (account 2 2 raw3 1 lines3 copies3 list_3 2 0 1 eq_refl eq_refl eq_refl). Qed.
Theorem ledger_3 : SeparateLines 2 2 raw3 1 lines3.
Proof. exact (partition 2 2 raw3 1 lines3 copies3 list_3). Qed.
Definition path3_0 (i : nat) : nat := nth i [1;0] 0.
Definition group3_0 (i : nat) : bool := nth i [true;true] false.
Theorem route_3_0 : Produces 2 2 raw3 group3_0 path3_0 /\ Serial 2 2 raw3 path3_0=1.
Proof. exact (decoded 2 2 raw3 path3_0 group3_0 1 eq_refl eq_refl). Qed.
Definition path3_1 (i : nat) : nat := nth i [0;0] 0.
Definition group3_1 (i : nat) : bool := nth i [true;false] false.
Theorem route_3_1 : Produces 2 2 raw3 group3_1 path3_1 /\ Serial 2 2 raw3 path3_1=0.
Proof. exact (decoded 2 2 raw3 path3_1 group3_1 0 eq_refl eq_refl). Qed.
Theorem witness_3_0 : Overlap 2 2 raw3 group3_0 group3_1 1 0 false.
Proof. exact (comparePaths 2 2 raw3 path3_0 path3_1 group3_0 group3_1 1 0 route_3_0 route_3_1 false eq_refl eq_refl eq_refl). Qed.

Definition raw4 (i x : nat) : bool := nth x (nth i [[]] []) false.
Definition lines4 (i x : nat) : bool := nth x (nth i [] []) false.
Definition copies4 (i : nat) : nat := nth i [] 0.
Theorem list_4 : ReceiptRows 1 0 raw4 0 lines4 copies4.
Proof. exact (checkRows 1 0 raw4 0 lines4 copies4 ltac:(vm_compute;reflexivity)). Qed.
Theorem cost_4 : Audit 1 0 raw4 0 lines4 copies4 0 0 0.
Proof. exact (account 1 0 raw4 0 lines4 copies4 list_4 0 0 0 eq_refl eq_refl eq_refl). Qed.
Theorem ledger_4 : SeparateLines 1 0 raw4 0 lines4.
Proof. exact (partition 1 0 raw4 0 lines4 copies4 list_4). Qed.

Definition raw5 (i x : nat) : bool := nth x (nth i [] []) false.
Definition lines5 (i x : nat) : bool := nth x (nth i [[]] []) false.
Definition copies5 (i : nat) : nat := nth i [1] 0.
Theorem list_5 : ReceiptRows 0 0 raw5 1 lines5 copies5.
Proof. exact (checkRows 0 0 raw5 1 lines5 copies5 ltac:(vm_compute;reflexivity)). Qed.
Theorem cost_5 : Audit 0 0 raw5 1 lines5 copies5 1 0 0.
Proof. exact (account 0 0 raw5 1 lines5 copies5 list_5 1 0 0 eq_refl eq_refl eq_refl). Qed.
Theorem ledger_5 : SeparateLines 0 0 raw5 1 lines5.
Proof. exact (partition 0 0 raw5 1 lines5 copies5 list_5). Qed.
Definition path5_0 (i : nat) : nat := nth i [] 0.
Definition group5_0 (i : nat) : bool := nth i [] false.
Theorem route_5_0 : Produces 0 0 raw5 group5_0 path5_0 /\ Serial 0 0 raw5 path5_0=0.
Proof. exact (decoded 0 0 raw5 path5_0 group5_0 0 eq_refl eq_refl). Qed.

Definition raw6 (i x : nat) : bool := nth x (nth i [[true;true;false];[true;false;true];[false;true;true]] []) false.
Definition lines6 (i x : nat) : bool := nth x (nth i [[true;true;false];[true;false;true];[false;true;true]] []) false.
Definition copies6 (i : nat) : nat := nth i [2;2;2] 0.
Theorem list_6 : ReceiptRows 3 3 raw6 3 lines6 copies6.
Proof. exact (checkRows 3 3 raw6 3 lines6 copies6 ltac:(vm_compute;reflexivity)). Qed.
Theorem cost_6 : Audit 3 3 raw6 3 lines6 copies6 8 3 2.
Proof. exact (account 3 3 raw6 3 lines6 copies6 list_6 8 3 2 eq_refl eq_refl eq_refl). Qed.
Theorem ledger_6 : SeparateLines 3 3 raw6 3 lines6.
Proof. exact (partition 3 3 raw6 3 lines6 copies6 list_6). Qed.
Definition path6_0 (i : nat) : nat := nth i [1;0;1] 0.
Definition group6_0 (i : nat) : bool := nth i [true;true;false] false.
Theorem route_6_0 : Produces 3 3 raw6 group6_0 path6_0 /\ Serial 3 3 raw6 path6_0=4.
Proof. exact (decoded 3 3 raw6 path6_0 group6_0 4 eq_refl eq_refl). Qed.
Definition path6_1 (i : nat) : nat := nth i [0;0;1] 0.
Definition group6_1 (i : nat) : bool := nth i [true;true;false] false.
Theorem route_6_1 : Produces 3 3 raw6 group6_1 path6_1 /\ Serial 3 3 raw6 path6_1=0.
Proof. exact (decoded 3 3 raw6 path6_1 group6_1 0 eq_refl eq_refl). Qed.
Definition path6_2 (i : nat) : nat := nth i [1;0;2] 0.
Definition group6_2 (i : nat) : bool := nth i [true;true;true] false.
Theorem route_6_2 : Produces 3 3 raw6 group6_2 path6_2 /\ Serial 3 3 raw6 path6_2=5.
Proof. exact (decoded 3 3 raw6 path6_2 group6_2 5 eq_refl eq_refl). Qed.
Definition path6_3 (i : nat) : nat := nth i [1;2;1] 0.
Definition group6_3 (i : nat) : bool := nth i [false;true;true] false.
Theorem route_6_3 : Produces 3 3 raw6 group6_3 path6_3 /\ Serial 3 3 raw6 path6_3=6.
Proof. exact (decoded 3 3 raw6 path6_3 group6_3 6 eq_refl eq_refl). Qed.
Theorem witness_6_0 : Overlap 3 3 raw6 group6_0 group6_1 4 0 true.
Proof. exact (comparePaths 3 3 raw6 path6_0 path6_1 group6_0 group6_1 4 0 route_6_0 route_6_1 true eq_refl eq_refl eq_refl). Qed.
Theorem witness_6_1 : Overlap 3 3 raw6 group6_2 group6_3 5 6 false.
Proof. exact (comparePaths 3 3 raw6 path6_2 path6_3 group6_2 group6_3 5 6 route_6_2 route_6_3 false eq_refl eq_refl eq_refl). Qed.

Definition raw7 (i x : nat) : bool := nth x (nth i [[true;true;false;false];[false;false;true;true]] []) false.
Definition lines7 (i x : nat) : bool := nth x (nth i [[true;false;true;false];[false;true;true;false];[true;false;false;true];[false;true;false;true]] []) false.
Definition copies7 (i : nat) : nat := nth i [1;1;1;1] 0.
Theorem list_7 : ReceiptRows 2 4 raw7 4 lines7 copies7.
Proof. exact (checkRows 2 4 raw7 4 lines7 copies7 ltac:(vm_compute;reflexivity)). Qed.
Theorem cost_7 : Audit 2 4 raw7 4 lines7 copies7 4 0 0.
Proof. exact (account 2 4 raw7 4 lines7 copies7 list_7 4 0 0 eq_refl eq_refl eq_refl). Qed.
Theorem ledger_7 : SeparateLines 2 4 raw7 4 lines7.
Proof. exact (partition 2 4 raw7 4 lines7 copies7 list_7). Qed.
Definition path7_0 (i : nat) : nat := nth i [1;3] 0.
Definition group7_0 (i : nat) : bool := nth i [false;true;false;true] false.
Theorem route_7_0 : Produces 2 4 raw7 group7_0 path7_0 /\ Serial 2 4 raw7 path7_0=3.
Proof. exact (decoded 2 4 raw7 path7_0 group7_0 3 eq_refl eq_refl). Qed.

Definition raw8 (i x : nat) : bool := nth x (nth i [[true;false;false;false];[false;true;false;false];[false;false;true;false];[false;false;false;true]] []) false.
Definition lines8 (i x : nat) : bool := nth x (nth i [[true;true;true;true]] []) false.
Definition copies8 (i : nat) : nat := nth i [1] 0.
Theorem list_8 : ReceiptRows 4 4 raw8 1 lines8 copies8.
Proof. exact (checkRows 4 4 raw8 1 lines8 copies8 ltac:(vm_compute;reflexivity)). Qed.
Theorem cost_8 : Audit 4 4 raw8 1 lines8 copies8 1 0 0.
Proof. exact (account 4 4 raw8 1 lines8 copies8 list_8 1 0 0 eq_refl eq_refl eq_refl). Qed.
Theorem ledger_8 : SeparateLines 4 4 raw8 1 lines8.
Proof. exact (partition 4 4 raw8 1 lines8 copies8 list_8). Qed.
Definition path8_0 (i : nat) : nat := nth i [0;1;2;3] 0.
Definition group8_0 (i : nat) : bool := nth i [true;true;true;true] false.
Theorem route_8_0 : Produces 4 4 raw8 group8_0 path8_0 /\ Serial 4 4 raw8 path8_0=0.
Proof. exact (decoded 4 4 raw8 path8_0 group8_0 0 eq_refl eq_refl). Qed.

Definition raw9 (i x : nat) : bool := nth x (nth i [[true;true;false;false];[true;false;true;false];[false;false;false;false]] []) false.
Definition lines9 (i x : nat) : bool := nth x (nth i [] []) false.
Definition copies9 (i : nat) : nat := nth i [] 0.
Theorem list_9 : ReceiptRows 3 4 raw9 0 lines9 copies9.
Proof. exact (checkRows 3 4 raw9 0 lines9 copies9 ltac:(vm_compute;reflexivity)). Qed.
Theorem cost_9 : Audit 3 4 raw9 0 lines9 copies9 0 0 0.
Proof. exact (account 3 4 raw9 0 lines9 copies9 list_9 0 0 0 eq_refl eq_refl eq_refl). Qed.
Theorem ledger_9 : SeparateLines 3 4 raw9 0 lines9.
Proof. exact (partition 3 4 raw9 0 lines9 copies9 list_9). Qed.

Definition raw10 (i x : nat) : bool := nth x (nth i [[true;true;true];[true;true;true];[true;true;true]] []) false.
Definition lines10 (i x : nat) : bool := nth x (nth i [[true;false;false];[false;true;false];[false;false;true]] []) false.
Definition copies10 (i : nat) : nat := nth i [1;1;1] 0.
Theorem list_10 : ReceiptRows 3 3 raw10 3 lines10 copies10.
Proof. exact (checkRows 3 3 raw10 3 lines10 copies10 ltac:(vm_compute;reflexivity)). Qed.
Theorem cost_10 : Audit 3 3 raw10 3 lines10 copies10 27 0 24.
Proof. exact (account 3 3 raw10 3 lines10 copies10 list_10 27 0 24 eq_refl eq_refl eq_refl). Qed.
Theorem ledger_10 : SeparateLines 3 3 raw10 3 lines10.
Proof. exact (partition 3 3 raw10 3 lines10 copies10 list_10). Qed.
Definition path10_0 (i : nat) : nat := nth i [1;0;0] 0.
Definition group10_0 (i : nat) : bool := nth i [true;true;false] false.
Theorem route_10_0 : Produces 3 3 raw10 group10_0 path10_0 /\ Serial 3 3 raw10 path10_0=9.
Proof. exact (decoded 3 3 raw10 path10_0 group10_0 9 eq_refl eq_refl). Qed.
Definition path10_1 (i : nat) : nat := nth i [0;0;0] 0.
Definition group10_1 (i : nat) : bool := nth i [true;false;false] false.
Theorem route_10_1 : Produces 3 3 raw10 group10_1 path10_1 /\ Serial 3 3 raw10 path10_1=0.
Proof. exact (decoded 3 3 raw10 path10_1 group10_1 0 eq_refl eq_refl). Qed.
Definition path10_2 (i : nat) : nat := nth i [1;1;1] 0.
Definition group10_2 (i : nat) : bool := nth i [false;true;false] false.
Theorem route_10_2 : Produces 3 3 raw10 group10_2 path10_2 /\ Serial 3 3 raw10 path10_2=13.
Proof. exact (decoded 3 3 raw10 path10_2 group10_2 13 eq_refl eq_refl). Qed.
Theorem witness_10_0 : Overlap 3 3 raw10 group10_0 group10_1 9 0 false.
Proof. exact (comparePaths 3 3 raw10 path10_0 path10_1 group10_0 group10_1 9 0 route_10_0 route_10_1 false eq_refl eq_refl eq_refl). Qed.
Theorem witness_10_1 : Overlap 3 3 raw10 group10_0 group10_2 9 13 false.
Proof. exact (comparePaths 3 3 raw10 path10_0 path10_2 group10_0 group10_2 9 13 route_10_0 route_10_2 false eq_refl eq_refl eq_refl). Qed.

Definition raw11 (i x : nat) : bool := nth x (nth i [[true;true;false;false;false];[true;false;true;false;false];[false;true;true;false;false];[true;false;false;true;false];[false;true;false;true;false];[false;false;true;true;false]] []) false.
Definition lines11 (i x : nat) : bool := nth x (nth i [[true;true;true;false;false];[true;true;false;true;false];[true;false;true;true;false];[false;true;true;true;false]] []) false.
Definition copies11 (i : nat) : nat := nth i [8;8;8;8] 0.
Theorem list_11 : ReceiptRows 6 5 raw11 4 lines11 copies11.
Proof. exact (checkRows 6 5 raw11 4 lines11 copies11 ltac:(vm_compute;reflexivity)). Qed.
Theorem cost_11 : Audit 6 5 raw11 4 lines11 copies11 64 28 32.
Proof. exact (account 6 5 raw11 4 lines11 copies11 list_11 64 28 32 eq_refl eq_refl eq_refl). Qed.
Theorem ledger_11 : SeparateLines 6 5 raw11 4 lines11.
Proof. exact (partition 6 5 raw11 4 lines11 copies11 list_11). Qed.
Definition path11_0 (i : nat) : nat := nth i [1;0;1;0;1;2] 0.
Definition group11_0 (i : nat) : bool := nth i [true;true;true;false;false] false.
Theorem route_11_0 : Produces 6 5 raw11 group11_0 path11_0 /\ Serial 6 5 raw11 path11_0=32.
Proof. exact (decoded 6 5 raw11 path11_0 group11_0 32 eq_refl eq_refl). Qed.
Definition path11_1 (i : nat) : nat := nth i [0;0;1;0;1;2] 0.
Definition group11_1 (i : nat) : bool := nth i [true;true;true;false;false] false.
Theorem route_11_1 : Produces 6 5 raw11 group11_1 path11_1 /\ Serial 6 5 raw11 path11_1=0.
Proof. exact (decoded 6 5 raw11 path11_1 group11_1 0 eq_refl eq_refl). Qed.
Definition path11_2 (i : nat) : nat := nth i [1;0;2;0;3;2] 0.
Definition group11_2 (i : nat) : bool := nth i [true;true;true;true;false] false.
Theorem route_11_2 : Produces 6 5 raw11 group11_2 path11_2 /\ Serial 6 5 raw11 path11_2=42.
Proof. exact (decoded 6 5 raw11 path11_2 group11_2 42 eq_refl eq_refl). Qed.
Definition path11_3 (i : nat) : nat := nth i [1;2;1;3;1;2] 0.
Definition group11_3 (i : nat) : bool := nth i [false;true;true;true;false] false.
Theorem route_11_3 : Produces 6 5 raw11 group11_3 path11_3 /\ Serial 6 5 raw11 path11_3=52.
Proof. exact (decoded 6 5 raw11 path11_3 group11_3 52 eq_refl eq_refl). Qed.
Theorem witness_11_0 : Overlap 6 5 raw11 group11_0 group11_1 32 0 true.
Proof. exact (comparePaths 6 5 raw11 path11_0 path11_1 group11_0 group11_1 32 0 route_11_0 route_11_1 true eq_refl eq_refl eq_refl). Qed.
Theorem witness_11_1 : Overlap 6 5 raw11 group11_2 group11_3 42 52 false.
Proof. exact (comparePaths 6 5 raw11 path11_2 path11_3 group11_2 group11_3 42 52 route_11_2 route_11_3 false eq_refl eq_refl eq_refl). Qed.
