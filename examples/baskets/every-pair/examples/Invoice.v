From Stdlib Require Import Arith Bool Lia List.
Import ListNotations.
Require Import RunNames LineItems EveryQuote DecisionTime AllPairs.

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

Definition served t k m d (f:Mark) :=
  allTests m (fun i => allTests (Ways t k) (fun b =>
    oneTest m (fun j => f j && Reads t d j (Trim t k d i b)))).
Lemma coverage t k m d f (ok:served t k m d f=true) : Covers t k m d f.
Proof.
  intros a lim [i [hi matchA]]. destruct (spread_law t k a lim) as [b [hb u]].
  pose proof (proj1 (allTests_iff _ _) (proj1 (allTests_iff _ _) ok i hi) b hb) as h.
  destruct (oneTest_sound _ _ h) as [j [hj both']]. apply Bool.andb_true_iff in both'.
  destruct both' as [on yes]. exists j. split;[exact hj|]. split;[exact on|].
  intros x hx v. apply (proj1 (read_law _ _ _ _) yes x hx).
  apply Bool.andb_true_iff. exact (conj (u x hx v) (matchA x hx v)).
Qed.

Definition sound t k m d (f:Mark) :=
  served t k m d f && allTests m (fun i => negb (f i) || Lock t k m d f i).
Definition graph t k m d f (x:Menu) :=
  allTests m (fun i => allTests m (fun j => Bool.eqb (x i j) (Need t k m d f i j))).
Definition enough t k m d (f:Mark) :=
  allTests m (fun i => negb (f i) || Ready t k m d f i).

Definition Report t k m d f (x:Menu) good :=
  FinalOnly t k m d f /\
  (forall i j,i<m -> j<m -> (x i j=true <-> Must t k m d f i j)) /\
  (good=true <-> TrustPairs t k m d f).

Theorem report t k m d f x good
    (reach:sound t k m d f=true) (table:graph t k m d f x=true)
    (value:enough t k m d f=good) : Report t k m d f x good.
Proof.
  assert (final:FinalOnly t k m d f).
  { apply Bool.andb_true_iff in reach. destruct reach as [ok all].
    split;[exact (coverage _ _ _ _ _ ok)|]. intros i hi on.
    rewrite allTests_iff in all. specialize (all i hi). rewrite on in all.
    exact (proj1 (lock_law _ _ _ _ _ _) all). }
  split;[exact final|]. split.
  - intros i j hi hj.
    assert (e:x i j=Need t k m d f i j).
    { apply Bool.eqb_prop. exact (proj1 (allTests_iff _ _) (proj1 (allTests_iff _ _) table i hi) j hj). }
    rewrite e. symmetry. exact (forced_law t k m d f i j final hi hj).
  - rewrite <- value. unfold enough. rewrite allTests_iff. split.
    + intro h. apply (proj2 (test_law t k m d f final)). intros i hi on.
      specialize (h i hi). rewrite on in h. exact h.
    + intros trust i hi. destruct (f i) eqn:e;[|reflexivity].
      exact (proj1 (test_law _ _ _ _ _ final) trust i hi e).
Qed.

Definition Foil t k m d f i (r:View) :=
  let p := Probe m f i (Need t k m d f i) in
  (forall j,j<m -> r j=p j) /\ Order m p /\ PassesPairs t k m d f p /\ ~Ends t k m d p f.

Theorem foil t k m d f x (r:Report t k m d f x false)
    i (p:View) (hi:i<m) (yes:f i=true) (no:Ready t k m d f i=false)
    (link:allTests m (fun j => sameN (p j) (Probe m f i (Need t k m d f i) j))=true) :
    Foil t k m d f i p.
Proof.
  split.
  - intros j hj. apply Nat.eqb_eq. exact (proj1 (allTests_iff _ _) link j hj).
  - split;[apply order_law|]. split.
    + exact (earliest_law _ _ _ _ _ i (proj1 r) hi).
    + exact (expose_law _ _ _ _ _ i (proj1 r) hi yes no).
Qed.

Theorem no_sole t k m d f i (hi:i<m)
    (on:f i=true) (miss:Lock t k m d f i=false) : ~FinalOnly t k m d f.
Proof.
  intro y. pose proof (proj2 (lock_law _ _ _ _ _ _) (proj2 y i hi on)) as u.
  unfold eqB,lit in u. congruence.
Qed.

Theorem lost t k m d f a i (hi:i<m)
    (small:size t a<=k) (yes:Reads t d i a=true)
    (no:allTests m (fun j => negb (f j && Reads t d j a))=true) : ~FinalOnly t k m d f.
Proof.
  intro y. destruct (proj1 y a small (ex_intro _ i (conj hi (proj1 (read_law _ _ _ _) yes)))) as [j [hj [on v]]].
  rewrite allTests_iff in no. specialize (no j hj).
  pose proof (proj2 (read_law _ _ _ _) v) as p.
  unfold eqB,lit in p,on. rewrite on,p in no. discriminate.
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

Definition contained m (a s:Mark) := allTests m (fun j => negb (a j) || s j).
Definition active m h (b:Menu) s := oneTest h (fun i => contained m (b i) s).

Lemma subset_ok m a s : contained m a s=true <-> Sub m a s.
Proof.
  unfold contained. rewrite allTests_iff. split.
  - intros v j hj on. specialize (v j hj). rewrite on in v. exact v.
  - intros ok j hj. destruct (a j) eqn:e;[exact (ok j hj e)|reflexivity].
Qed.

Lemma one_iff n v : oneTest n v=true <-> exists i,i<n /\ v i=true.
Proof.
  split;[apply oneTest_sound|]. intros [i [l y]]. induction n as [|n ih];[lia|].
  cbn [oneTest]. apply Bool.orb_true_iff. destruct (Nat.eq_dec i n) as [->|a].
  - right;assumption.
  - left. apply ih. lia.
Qed.

Definition Patterns t k m d f i h (b:Menu) :=
  (forall s,Lock t k m d (Still f s) i=true <->
    exists u,u<h /\ Sub m (b u) s) /\
  (forall u v,u<h -> v<h -> Sub m (b u) (b v) -> u=v).

Definition minimal m h (b:Menu) :=
  allTests h (fun u => allTests h (fun v => sameN u v || negb (contained m (b u) (b v)))).

Theorem patterns t k m d f i h b
    (survey:cube m (fun s => Bool.eqb (Lock t k m d (Still f s) i) (active m h b s))=true)
    (small:minimal m h b=true) : Patterns t k m d f i h b.
Proof.
  split.
  - intro s. destruct (cube_ok _ _ survey s) as [v [eq u]]. apply Bool.eqb_prop in u.
    assert (fixLive:forall j,j<m -> Still f s j=Still f v j).
    { intros j hj. unfold Still. rewrite (eq _ hj). reflexivity. }
    split.
    + intro yes. destruct (proj1 (lock_law _ _ _ _ _ _) yes) as [a [l [y only]]].
      assert (hit:Lock t k m d (Still f v) i=true).
      { apply (proj2 (lock_law _ _ _ _ _ _)). exists a. split;[assumption|]. split;[assumption|].
        intros j hj ne z. rewrite <- (fixLive _ hj). exact (only j hj ne z). }
      rewrite u in hit. destruct (oneTest_sound _ _ hit) as [x [hx w]].
      exists x. split;[exact hx|]. intros j hj on. rewrite (eq _ hj).
      exact (proj1 (subset_ok _ _ _) w j hj on).
    + intros [x [hx y]]. assert (ok:Sub m (b x) v).
      { intros j hj on. rewrite <- (eq _ hj). exact (y j hj on). }
      assert (hit:active m h b v=true).
      { apply one_iff. exists x. split;[assumption|apply subset_ok;assumption]. }
      rewrite <- u in hit. destruct (proj1 (lock_law _ _ _ _ _ _) hit) as [a [l [yes only]]].
      apply (proj2 (lock_law _ _ _ _ _ _)). exists a. split;[assumption|]. split;[assumption|].
      intros j hj ne z. rewrite (fixLive _ hj). exact (only j hj ne z).
  - intros x y hx hy sub. unfold minimal in small. rewrite allTests_iff in small.
    specialize (small x hx). rewrite allTests_iff in small. specialize (small y hy).
    rewrite (proj2 (subset_ok _ _ _) sub),Bool.orb_false_r in small. apply Nat.eqb_eq. exact small.
Qed.

Definition explains t k m d (f:Mark) i a (b:Mark) :=
  (size t a<=?k) && (Reads t d i a &&
    allTests m (fun j => Bool.eqb (b j) (negb (sameN i j) && Reads t d j a) && (negb (b j) || negb (f j)))).

Theorem example_set t k m d f i a b (v:explains t k m d f i a b=true) :
    Alone t k m d f i a /\ (forall j,j<m -> (b j=true <-> i<>j /\ Accept t d j a)).
Proof.
  unfold explains in v. rewrite !Bool.andb_true_iff in v. destruct v as [cost [yes all]].
  rewrite allTests_iff in all.
  assert (exactSet:forall j,j<m -> (b j=true <-> i<>j /\ Accept t d j a)).
  { intros j l. specialize (all j l). apply Bool.andb_true_iff in all.
    pose proof (Bool.eqb_prop _ _ (proj1 all)) as eq. rewrite eq.
    unfold sameN. rewrite Bool.andb_true_iff,Bool.negb_true_iff,Nat.eqb_neq. apply and_iff_compat_l.
    exact (read_law _ _ _ _). }
  split;[|exact exactSet]. split;[apply Nat.leb_le;exact cost|]. split;[exact (proj1 (read_law _ _ _ _) yes)|].
  intros j hj ne u.
  pose proof (proj2 (exactSet j hj) (conj ne u)) as pass.
  specialize (all j hj). apply Bool.andb_true_iff in all. destruct all as [_ check].
  rewrite pass in check. apply Bool.negb_true_iff. exact check.
Qed.

Definition raw0 (i x : nat) : bool := nth x (nth i [[false;true;true;true];[true;false;true;true];[true;true;false;false];[false;false;true;true];[false;true;true;false]] []) false.
Definition keep0 (i : nat) : bool := nth i [false;false;true;true;false] false.
Definition matrix0 (i x : nat) : bool := nth x (nth i [[false;false;false;false;false];[false;false;false;false;false];[false;false;false;false;false];[false;false;false;false;false];[false;false;false;false;false]] []) false.
Theorem report_0 : Report 4 1 5 raw0 keep0 matrix0 false.
Proof. exact (report 4 1 5 raw0 keep0 matrix0 false eq_refl eq_refl eq_refl). Qed.
Definition rank0 (i : nat) : nat := nth i [1;2;4;0;3] 0.
Theorem foil_0 : Foil 4 1 5 raw0 keep0 3 rank0.
Proof. exact (foil 4 1 5 raw0 keep0 matrix0 report_0 3 rank0 ltac:(lia) eq_refl eq_refl eq_refl). Qed.
Definition sets0_2 (i x : nat) : bool := nth x (nth i [[false;false;false;false;false]] []) false.
Theorem choices_0_2 : Patterns 4 1 5 raw0 keep0 2 1 sets0_2.
Proof. exact (patterns 4 1 5 raw0 keep0 2 1 sets0_2 eq_refl eq_refl). Qed.
Definition test0_2_0 (i : nat) : bool := nth i [false;false;true;false] false.
Theorem witness_0_2_0 : Alone 4 1 5 raw0 keep0 2 test0_2_0 /\ (forall x,x<5 -> (sets0_2 0 x=true <-> 2<>x /\ Accept 4 raw0 x test0_2_0)).
Proof. exact (example_set 4 1 5 raw0 keep0 2 test0_2_0 (sets0_2 0) eq_refl). Qed.
Definition sets0_3 (i x : nat) : bool := nth x (nth i [[false;true;false;false;false];[true;false;false;false;true]] []) false.
Theorem choices_0_3 : Patterns 4 1 5 raw0 keep0 3 2 sets0_3.
Proof. exact (patterns 4 1 5 raw0 keep0 3 2 sets0_3 eq_refl eq_refl). Qed.
Definition test0_3_0 (i : nat) : bool := nth i [false;true;false;false] false.
Theorem witness_0_3_0 : Alone 4 1 5 raw0 keep0 3 test0_3_0 /\ (forall x,x<5 -> (sets0_3 0 x=true <-> 3<>x /\ Accept 4 raw0 x test0_3_0)).
Proof. exact (example_set 4 1 5 raw0 keep0 3 test0_3_0 (sets0_3 0) eq_refl). Qed.
Definition test0_3_1 (i : nat) : bool := nth i [true;false;false;false] false.
Theorem witness_0_3_1 : Alone 4 1 5 raw0 keep0 3 test0_3_1 /\ (forall x,x<5 -> (sets0_3 1 x=true <-> 3<>x /\ Accept 4 raw0 x test0_3_1)).
Proof. exact (example_set 4 1 5 raw0 keep0 3 test0_3_1 (sets0_3 1) eq_refl). Qed.

Definition raw1 (i x : nat) : bool := nth x (nth i [[false;true;true;true];[true;false;true;true];[true;true;false;false];[false;false;true;true];[false;true;true;false]] []) false.
Definition keep1 (i : nat) : bool := nth i [true;true;true;false;false] false.
Definition matrix1 (i x : nat) : bool := nth x (nth i [[false;false;false;true;true];[false;false;false;true;false];[false;false;false;false;false];[false;false;false;false;false];[false;false;false;false;false]] []) false.
Theorem report_1 : Report 4 1 5 raw1 keep1 matrix1 true.
Proof. exact (report 4 1 5 raw1 keep1 matrix1 true eq_refl eq_refl eq_refl). Qed.
Definition sets1_0 (i x : nat) : bool := nth x (nth i [[false;false;false;true;true]] []) false.
Theorem choices_1_0 : Patterns 4 1 5 raw1 keep1 0 1 sets1_0.
Proof. exact (patterns 4 1 5 raw1 keep1 0 1 sets1_0 eq_refl eq_refl). Qed.
Definition test1_0_0 (i : nat) : bool := nth i [true;false;false;false] false.
Theorem witness_1_0_0 : Alone 4 1 5 raw1 keep1 0 test1_0_0 /\ (forall x,x<5 -> (sets1_0 0 x=true <-> 0<>x /\ Accept 4 raw1 x test1_0_0)).
Proof. exact (example_set 4 1 5 raw1 keep1 0 test1_0_0 (sets1_0 0) eq_refl). Qed.
Definition sets1_1 (i x : nat) : bool := nth x (nth i [[false;false;false;true;false]] []) false.
Theorem choices_1_1 : Patterns 4 1 5 raw1 keep1 1 1 sets1_1.
Proof. exact (patterns 4 1 5 raw1 keep1 1 1 sets1_1 eq_refl eq_refl). Qed.
Definition test1_1_0 (i : nat) : bool := nth i [false;true;false;false] false.
Theorem witness_1_1_0 : Alone 4 1 5 raw1 keep1 1 test1_1_0 /\ (forall x,x<5 -> (sets1_1 0 x=true <-> 1<>x /\ Accept 4 raw1 x test1_1_0)).
Proof. exact (example_set 4 1 5 raw1 keep1 1 test1_1_0 (sets1_1 0) eq_refl). Qed.
Definition sets1_2 (i x : nat) : bool := nth x (nth i [[false;false;false;false;false]] []) false.
Theorem choices_1_2 : Patterns 4 1 5 raw1 keep1 2 1 sets1_2.
Proof. exact (patterns 4 1 5 raw1 keep1 2 1 sets1_2 eq_refl eq_refl). Qed.
Definition test1_2_0 (i : nat) : bool := nth i [false;false;true;false] false.
Theorem witness_1_2_0 : Alone 4 1 5 raw1 keep1 2 test1_2_0 /\ (forall x,x<5 -> (sets1_2 0 x=true <-> 2<>x /\ Accept 4 raw1 x test1_2_0)).
Proof. exact (example_set 4 1 5 raw1 keep1 2 test1_2_0 (sets1_2 0) eq_refl). Qed.

Definition raw2 (i x : nat) : bool := nth x (nth i [[false;true;true;true];[true;false;true;true];[true;true;false;false];[false;false;true;true];[false;true;true;false]] []) false.
Definition keep2 (i : nat) : bool := nth i [false;true;true;false;true] false.
Definition matrix2 (i x : nat) : bool := nth x (nth i [[false;false;false;false;false];[false;false;false;true;false];[false;false;false;false;false];[false;false;false;false;false];[true;false;false;true;false]] []) false.
Theorem report_2 : Report 4 1 5 raw2 keep2 matrix2 true.
Proof. exact (report 4 1 5 raw2 keep2 matrix2 true eq_refl eq_refl eq_refl). Qed.
Definition sets2_1 (i x : nat) : bool := nth x (nth i [[false;false;false;true;false]] []) false.
Theorem choices_2_1 : Patterns 4 1 5 raw2 keep2 1 1 sets2_1.
Proof. exact (patterns 4 1 5 raw2 keep2 1 1 sets2_1 eq_refl eq_refl). Qed.
Definition test2_1_0 (i : nat) : bool := nth i [false;true;false;false] false.
Theorem witness_2_1_0 : Alone 4 1 5 raw2 keep2 1 test2_1_0 /\ (forall x,x<5 -> (sets2_1 0 x=true <-> 1<>x /\ Accept 4 raw2 x test2_1_0)).
Proof. exact (example_set 4 1 5 raw2 keep2 1 test2_1_0 (sets2_1 0) eq_refl). Qed.
Definition sets2_2 (i x : nat) : bool := nth x (nth i [[false;false;false;false;false]] []) false.
Theorem choices_2_2 : Patterns 4 1 5 raw2 keep2 2 1 sets2_2.
Proof. exact (patterns 4 1 5 raw2 keep2 2 1 sets2_2 eq_refl eq_refl). Qed.
Definition test2_2_0 (i : nat) : bool := nth i [false;false;true;false] false.
Theorem witness_2_2_0 : Alone 4 1 5 raw2 keep2 2 test2_2_0 /\ (forall x,x<5 -> (sets2_2 0 x=true <-> 2<>x /\ Accept 4 raw2 x test2_2_0)).
Proof. exact (example_set 4 1 5 raw2 keep2 2 test2_2_0 (sets2_2 0) eq_refl). Qed.
Definition sets2_4 (i x : nat) : bool := nth x (nth i [[true;false;false;true;false]] []) false.
Theorem choices_2_4 : Patterns 4 1 5 raw2 keep2 4 1 sets2_4.
Proof. exact (patterns 4 1 5 raw2 keep2 4 1 sets2_4 eq_refl eq_refl). Qed.
Definition test2_4_0 (i : nat) : bool := nth i [true;false;false;false] false.
Theorem witness_2_4_0 : Alone 4 1 5 raw2 keep2 4 test2_4_0 /\ (forall x,x<5 -> (sets2_4 0 x=true <-> 4<>x /\ Accept 4 raw2 x test2_4_0)).
Proof. exact (example_set 4 1 5 raw2 keep2 4 test2_4_0 (sets2_4 0) eq_refl). Qed.

Definition raw3 (i x : nat) : bool := nth x (nth i [[false;true;true;true];[true;false;true;true];[true;true;false;false];[false;false;true;true];[false;true;true;false]] []) false.
Definition keep3 (i : nat) : bool := nth i [false;false;true;true;false] false.
Definition absent3 (i : nat) : bool := nth i [true;false;false;true] false.
Theorem report_3 : ~FinalOnly 4 2 5 raw3 keep3.
Proof. exact (lost 4 2 5 raw3 keep3 absent3 4 ltac:(lia) ltac:(apply Nat.leb_le;reflexivity) eq_refl eq_refl). Qed.

Definition raw4 (i x : nat) : bool := nth x (nth i [[false;false];[false;true];[true;false]] []) false.
Definition keep4 (i : nat) : bool := nth i [true;false;false] false.
Definition matrix4 (i x : nat) : bool := nth x (nth i [[false;false;false];[false;false;false];[false;false;false]] []) false.
Theorem report_4 : Report 2 1 3 raw4 keep4 matrix4 false.
Proof. exact (report 2 1 3 raw4 keep4 matrix4 false eq_refl eq_refl eq_refl). Qed.
Definition rank4 (i : nat) : nat := nth i [0;1;2] 0.
Theorem foil_4 : Foil 2 1 3 raw4 keep4 0 rank4.
Proof. exact (foil 2 1 3 raw4 keep4 matrix4 report_4 0 rank4 ltac:(lia) eq_refl eq_refl eq_refl). Qed.
Definition sets4_0 (i x : nat) : bool := nth x (nth i [[false;true;false];[false;false;true]] []) false.
Theorem choices_4_0 : Patterns 2 1 3 raw4 keep4 0 2 sets4_0.
Proof. exact (patterns 2 1 3 raw4 keep4 0 2 sets4_0 eq_refl eq_refl). Qed.
Definition test4_0_0 (i : nat) : bool := nth i [true;false] false.
Theorem witness_4_0_0 : Alone 2 1 3 raw4 keep4 0 test4_0_0 /\ (forall x,x<3 -> (sets4_0 0 x=true <-> 0<>x /\ Accept 2 raw4 x test4_0_0)).
Proof. exact (example_set 2 1 3 raw4 keep4 0 test4_0_0 (sets4_0 0) eq_refl). Qed.
Definition test4_0_1 (i : nat) : bool := nth i [false;true] false.
Theorem witness_4_0_1 : Alone 2 1 3 raw4 keep4 0 test4_0_1 /\ (forall x,x<3 -> (sets4_0 1 x=true <-> 0<>x /\ Accept 2 raw4 x test4_0_1)).
Proof. exact (example_set 2 1 3 raw4 keep4 0 test4_0_1 (sets4_0 1) eq_refl). Qed.

Definition raw5 (i x : nat) : bool := nth x (nth i [[false;false];[false;true];[true;false]] []) false.
Definition keep5 (i : nat) : bool := nth i [true;false;false] false.
Definition matrix5 (i x : nat) : bool := nth x (nth i [[false;false;false];[false;false;false];[false;false;false]] []) false.
Theorem report_5 : Report 2 2 3 raw5 keep5 matrix5 true.
Proof. exact (report 2 2 3 raw5 keep5 matrix5 true eq_refl eq_refl eq_refl). Qed.
Definition sets5_0 (i x : nat) : bool := nth x (nth i [[false;false;false]] []) false.
Theorem choices_5_0 : Patterns 2 2 3 raw5 keep5 0 1 sets5_0.
Proof. exact (patterns 2 2 3 raw5 keep5 0 1 sets5_0 eq_refl eq_refl). Qed.
Definition test5_0_0 (i : nat) : bool := nth i [true;true] false.
Theorem witness_5_0_0 : Alone 2 2 3 raw5 keep5 0 test5_0_0 /\ (forall x,x<3 -> (sets5_0 0 x=true <-> 0<>x /\ Accept 2 raw5 x test5_0_0)).
Proof. exact (example_set 2 2 3 raw5 keep5 0 test5_0_0 (sets5_0 0) eq_refl). Qed.

Definition raw6 (i x : nat) : bool := nth x (nth i [[false;false;false];[true;false;false];[false;true;false];[false;false;true]] []) false.
Definition keep6 (i : nat) : bool := nth i [true;false;false;false] false.
Definition matrix6 (i x : nat) : bool := nth x (nth i [[false;false;false;false];[false;false;false;false];[false;false;false;false];[false;false;false;false]] []) false.
Theorem report_6 : Report 3 2 4 raw6 keep6 matrix6 false.
Proof. exact (report 3 2 4 raw6 keep6 matrix6 false eq_refl eq_refl eq_refl). Qed.
Definition rank6 (i : nat) : nat := nth i [0;1;2;3] 0.
Theorem foil_6 : Foil 3 2 4 raw6 keep6 0 rank6.
Proof. exact (foil 3 2 4 raw6 keep6 matrix6 report_6 0 rank6 ltac:(lia) eq_refl eq_refl eq_refl). Qed.
Definition sets6_0 (i x : nat) : bool := nth x (nth i [[false;true;false;false];[false;false;true;false];[false;false;false;true]] []) false.
Theorem choices_6_0 : Patterns 3 2 4 raw6 keep6 0 3 sets6_0.
Proof. exact (patterns 3 2 4 raw6 keep6 0 3 sets6_0 eq_refl eq_refl). Qed.
Definition test6_0_0 (i : nat) : bool := nth i [false;true;true] false.
Theorem witness_6_0_0 : Alone 3 2 4 raw6 keep6 0 test6_0_0 /\ (forall x,x<4 -> (sets6_0 0 x=true <-> 0<>x /\ Accept 3 raw6 x test6_0_0)).
Proof. exact (example_set 3 2 4 raw6 keep6 0 test6_0_0 (sets6_0 0) eq_refl). Qed.
Definition test6_0_1 (i : nat) : bool := nth i [true;false;true] false.
Theorem witness_6_0_1 : Alone 3 2 4 raw6 keep6 0 test6_0_1 /\ (forall x,x<4 -> (sets6_0 1 x=true <-> 0<>x /\ Accept 3 raw6 x test6_0_1)).
Proof. exact (example_set 3 2 4 raw6 keep6 0 test6_0_1 (sets6_0 1) eq_refl). Qed.
Definition test6_0_2 (i : nat) : bool := nth i [true;true;false] false.
Theorem witness_6_0_2 : Alone 3 2 4 raw6 keep6 0 test6_0_2 /\ (forall x,x<4 -> (sets6_0 2 x=true <-> 0<>x /\ Accept 3 raw6 x test6_0_2)).
Proof. exact (example_set 3 2 4 raw6 keep6 0 test6_0_2 (sets6_0 2) eq_refl). Qed.

Definition raw7 (i x : nat) : bool := nth x (nth i [[false;false;false];[true;false;false];[false;true;false]] []) false.
Definition keep7 (i : nat) : bool := nth i [true;false;false] false.
Definition matrix7 (i x : nat) : bool := nth x (nth i [[false;false;false];[false;false;false];[false;false;false]] []) false.
Theorem report_7 : Report 3 2 3 raw7 keep7 matrix7 true.
Proof. exact (report 3 2 3 raw7 keep7 matrix7 true eq_refl eq_refl eq_refl). Qed.
Definition sets7_0 (i x : nat) : bool := nth x (nth i [[false;false;false]] []) false.
Theorem choices_7_0 : Patterns 3 2 3 raw7 keep7 0 1 sets7_0.
Proof. exact (patterns 3 2 3 raw7 keep7 0 1 sets7_0 eq_refl eq_refl). Qed.
Definition test7_0_0 (i : nat) : bool := nth i [true;true;false] false.
Theorem witness_7_0_0 : Alone 3 2 3 raw7 keep7 0 test7_0_0 /\ (forall x,x<3 -> (sets7_0 0 x=true <-> 0<>x /\ Accept 3 raw7 x test7_0_0)).
Proof. exact (example_set 3 2 3 raw7 keep7 0 test7_0_0 (sets7_0 0) eq_refl). Qed.

Definition raw8 (i x : nat) : bool := nth x (nth i [] []) false.
Definition keep8 (i : nat) : bool := nth i [] false.
Definition matrix8 (i x : nat) : bool := nth x (nth i [] []) false.
Theorem report_8 : Report 0 0 0 raw8 keep8 matrix8 true.
Proof. exact (report 0 0 0 raw8 keep8 matrix8 true eq_refl eq_refl eq_refl). Qed.

Definition raw9 (i x : nat) : bool := nth x (nth i [[];[]] []) false.
Definition keep9 (i : nat) : bool := nth i [true;true] false.
Theorem report_9 : ~FinalOnly 0 0 2 raw9 keep9.
Proof. exact (no_sole 0 0 2 raw9 keep9 0 ltac:(lia) eq_refl eq_refl). Qed.

Definition raw10 (i x : nat) : bool := nth x (nth i [[]] []) false.
Definition keep10 (i : nat) : bool := nth i [false] false.
Definition absent10 (i : nat) : bool := nth i [] false.
Theorem report_10 : ~FinalOnly 0 1 1 raw10 keep10.
Proof. exact (lost 0 1 1 raw10 keep10 absent10 0 ltac:(lia) ltac:(apply Nat.leb_le;reflexivity) eq_refl eq_refl). Qed.

Definition raw11 (i x : nat) : bool := nth x (nth i [[true;true];[true;true];[false;false]] []) false.
Definition keep11 (i : nat) : bool := nth i [false;true;false] false.
Definition matrix11 (i x : nat) : bool := nth x (nth i [[false;false;false];[true;false;true];[false;false;false]] []) false.
Theorem report_11 : Report 2 0 3 raw11 keep11 matrix11 true.
Proof. exact (report 2 0 3 raw11 keep11 matrix11 true eq_refl eq_refl eq_refl). Qed.
Definition sets11_1 (i x : nat) : bool := nth x (nth i [[true;false;true]] []) false.
Theorem choices_11_1 : Patterns 2 0 3 raw11 keep11 1 1 sets11_1.
Proof. exact (patterns 2 0 3 raw11 keep11 1 1 sets11_1 eq_refl eq_refl). Qed.
Definition test11_1_0 (i : nat) : bool := nth i [false;false] false.
Theorem witness_11_1_0 : Alone 2 0 3 raw11 keep11 1 test11_1_0 /\ (forall x,x<3 -> (sets11_1 0 x=true <-> 1<>x /\ Accept 2 raw11 x test11_1_0)).
Proof. exact (example_set 2 0 3 raw11 keep11 1 test11_1_0 (sets11_1 0) eq_refl). Qed.

Definition raw12 (i x : nat) : bool := nth x (nth i [[false;true];[true;false];[false;false];[true;true]] []) false.
Definition keep12 (i : nat) : bool := nth i [false;false;true;true] false.
Theorem report_12 : ~FinalOnly 2 1 4 raw12 keep12.
Proof. exact (no_sole 2 1 4 raw12 keep12 3 ltac:(lia) eq_refl eq_refl). Qed.

Definition raw13 (i x : nat) : bool := nth x (nth i [[false];[true];[true]] []) false.
Definition keep13 (i : nat) : bool := nth i [true;false;false] false.
Definition matrix13 (i x : nat) : bool := nth x (nth i [[false;false;false];[false;false;false];[false;false;false]] []) false.
Theorem report_13 : Report 1 1 3 raw13 keep13 matrix13 true.
Proof. exact (report 1 1 3 raw13 keep13 matrix13 true eq_refl eq_refl eq_refl). Qed.
Definition sets13_0 (i x : nat) : bool := nth x (nth i [[false;false;false]] []) false.
Theorem choices_13_0 : Patterns 1 1 3 raw13 keep13 0 1 sets13_0.
Proof. exact (patterns 1 1 3 raw13 keep13 0 1 sets13_0 eq_refl eq_refl). Qed.
Definition test13_0_0 (i : nat) : bool := nth i [true] false.
Theorem witness_13_0_0 : Alone 1 1 3 raw13 keep13 0 test13_0_0 /\ (forall x,x<3 -> (sets13_0 0 x=true <-> 0<>x /\ Accept 1 raw13 x test13_0_0)).
Proof. exact (example_set 1 1 3 raw13 keep13 0 test13_0_0 (sets13_0 0) eq_refl). Qed.
