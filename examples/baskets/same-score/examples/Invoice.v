From Stdlib Require Import Arith Bool Lia List.
Import ListNotations.
Require Import RunNames LineItems EveryQuote DecisionTime AllPairs BeforeGroups SameScore.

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

Definition ruleOK t k m d f i s :=
  negb (Gate t k m d f i s) && allTests m (fun j => negb (s j) ||
    (negb (f j) && Gate t k m d f i (Erase s j))).

Definition packOK t k m d f w i h b :=
  allTests h (fun j => (size m (b j)<=?w) && ruleOK t k m d f i (b j)) &&
    cube m (fun s => Gate t k m d f i s || active m h b s).

Definition Row t k m d f w i h (b:Menu) :=
  (forall j,j<h -> PrimeGroup t k m d f i (b j) /\ size m (b j)<=w) /\
    forall s,PrimeGroup t k m d f i s ->
      exists j,j<h /\ (forall x,x<m -> b j x=s x) /\ size m s<=w.

Theorem reachable t k m d f (reach:sound t k m d f=true) : FinalOnly t k m d f.
Proof.
  apply Bool.andb_true_iff in reach. destruct reach as [ok all].
  split;[exact (coverage _ _ _ _ _ ok)|]. intros i hi on.
  rewrite allTests_iff in all. specialize (all i hi). rewrite on in all.
  exact (proj1 (lock_law _ _ _ _ _ _) all).
Qed.

Lemma rule_ok t k m d f i s (x:ruleOK t k m d f i s=true) : PrimeGroup t k m d f i s.
Proof.
  apply Bool.andb_true_iff in x. destruct x as [failed yes].
  apply Bool.negb_true_iff in failed. rewrite allTests_iff in yes.
  assert (all:forall j,j<m -> s j=true -> f j=false /\ Gate t k m d f i (Erase s j)=true).
  { intros j hj on. specialize (yes j hj). rewrite on in yes. cbn [negb orb] in yes.
    rewrite Bool.andb_true_iff,Bool.negb_true_iff in yes. exact yes. }
  split;[intros j l b;exact (proj1 (all j l b))|].
  split;[assumption|intros j l b;exact (proj2 (all j l b))].
Qed.

Theorem check_row t k m d f (ok:FinalOnly t k m d f)
    w i h b (hi:i<m) (on:f i=true)
    (audit:packOK t k m d f w i h b=true) : Row t k m d f w i h b.
Proof.
  assert (focus:Focus t k m d f i) by exact (conj ok (conj hi on)).
  apply Bool.andb_true_iff in audit. destruct audit as [each survey].
  assert (all:forall j,j<h -> PrimeGroup t k m d f i (b j) /\ size m (b j)<=w).
  { intros j hj. rewrite allTests_iff in each. specialize (each j hj).
    apply Bool.andb_true_iff in each. destruct each as [l good].
    split;[apply rule_ok;exact good|apply Nat.leb_le;exact l]. }
  split;[exact all|]. intros s core.
  destruct (cube_ok _ _ survey s) as [v [eq test]].
  assert (failed:Gate t k m d f i v=false).
  { destruct (Gate t k m d f i v) eqn:y;[|reflexivity].
    destruct (proj1 (lock_law _ _ _ _ _ _) y) as [a [l [p only]]].
    assert (hit:Gate t k m d f i s=true).
    { apply (proj2 (lock_law _ _ _ _ _ _)). exists a. split;[assumption|]. split;[assumption|].
      intros j hj ne pass. specialize (only _ hj ne pass).
      unfold Live,Still,Opposite in only|-*. rewrite (eq _ hj). exact only. }
    pose proof (proj1 (proj2 core)) as no. unfold eqB,off in no. congruence. }
  cbn beta in test. rewrite failed in test.
  destruct (oneTest_sound h (fun x => contained m (b x) v) test) as [j [hj sub]].
  destruct (all j hj) as [z width].
  pose proof (proj2 (group_law _ _ _ _ _ _ _ focus (proj1 z)) (proj1 (proj2 z))) as req.
  assert (miss:~EarlierOne m (Avoid m f i s) i (b j)).
  { intros [x [hx [u early]]].
    assert (member:s x=true).
    { rewrite (eq _ hx). exact (proj1 (subset_ok _ _ _) sub x hx u). }
    apply (proj1 (proj2 (avoid_law _ _ _ _ _ _ _ focus (proj1 core)))).
    exists x. exact (conj hx (conj member early)). }
  pose proof (proj2 (one_law _ _ _ _ _ _ _ _ _ focus core hi on (proj1 z) req miss)) as same.
  exists j. split;[exact hj|]. split;[exact same|].
  rewrite <- (equal_size m (b j) s same). exact width.
Qed.


Definition checkedMap m n q g c (w:View) :=
  allTests n (fun i => lower (w i) q && FitsInside m (c (w i)) (g i)).
Definition NoLoss m t k d h l e w :=
  Certificate m (Ways t k) (Rivals t k d) (Ways h l) (Rivals h l e) w /\ Keeps m t k d h l e.

Theorem transfer m t k d h l e w
    (p:checkedMap m (Ways t k) (Ways h l) (Rivals t k d) (Rivals h l e) w=true) :
    NoLoss m t k d h l e w.
Proof.
  assert (c:Certificate m (Ways t k) (Rivals t k d) (Ways h l) (Rivals h l e) w).
  { intros i hi. destruct (proj1 (Bool.andb_true_iff _ _) (proj1 (allTests_iff _ _) p i hi)) as [b y].
    split;[apply Nat.ltb_lt;exact b|apply inside_law;exact y]. }
  split;[assumption|]. apply (proj2 (SameScore.bridge_law _ _ _ _ _ _ _)),(proj2 (map_law _ _ _ _ _)).
  exists w. assumption.
Qed.

Definition clockOK m (w r:View) := allTests m (fun j => sameN (w (r j)) j && sameN (r (w j)) j).
Definition Lost m t k d h l e b (w:View) :=
  let r:=TryFirst m (Rivals t k d b) in
  b<Ways t k /\ Order (S m) r /\ (forall j,j<S m -> w (r j)=j /\ r (w j)=j) /\
    Survives t k m d r /\ ~Survives h l m e r /\ ~Keeps m t k d h l e.

Theorem counter m t k d h l e b w (bound:b<Ways t k)
    (bad:Accepts (Ways h l) m (Rivals h l e) (Rivals t k d b)=false)
    (ok:clockOK (S m) w (TryFirst m (Rivals t k d b))=true) :
    Lost m t k d h l e b w.
Proof.
  destruct (break_law m t k d h l e b bound) as [old z]. pose proof (proj2 z bad) as no.
  pose proof (proj1 (SameScore.probe_law m (Rivals t k d b))) as ord.
  split;[exact bound|]. split;[exact ord|]. split.
  - intros j hj. pose proof (proj1 (allTests_iff _ _) ok j hj) as eq.
    unfold sameN in eq. rewrite Bool.andb_true_iff,!Nat.eqb_eq in eq. exact eq.
  - split;[exact old|]. split;[exact no|intro yes;exact (no (yes _ ord old))].
Qed.

Definition answer m t k d s := Accepts (Ways t k) m (Rivals t k d) s.
Definition cell m t k d h l e x y s :=
  PayIf (Bool.eqb (answer m t k d s) x && Bool.eqb (answer m h l e s) y).

Theorem counted m t k d h l e x y v (ok:Weighted m (cell m t k d h l e x y)=v) :
    Tally m (cell m t k d h l e x y)=v.
Proof.
  refine (eq_trans (weight_law m _ _) ok). intros s u eq.
  unfold cell,answer,eqN.
  rewrite (SameScore.local_read (Ways t k) m s u (Rivals t k d) eq),(SameScore.local_read (Ways h l) m s u (Rivals h l e) eq).
  reflexivity.
Qed.

Definition blue0 (i x : nat) : bool := nth x (nth i [[true;true;false;false;true];[false;false;true;true;false];[false;true;true;false;true];[false;false;false;true;true]] []) false.
Theorem target_blue0 : FinalOnly 4 1 6 (Bill blue0) FirstOnly.
Proof. exact (reachable 4 1 6 (Bill blue0) FirstOnly eq_refl). Qed.
Definition rules_blue0 (i x : nat) : bool := nth x (nth i [[false;false;true;false;true;false];[false;true;false;true;true;false];[false;false;false;true;false;true];[false;false;false;false;true;true]] []) false.
Theorem book_blue0 : Row 4 1 6 (Bill blue0) FirstOnly 5 0 4 rules_blue0.
Proof. exact (check_row 4 1 6 (Bill blue0) FirstOnly target_blue0 5 0 4 rules_blue0 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity)). Qed.
Definition gold0 (i x : nat) : bool := nth x (nth i [[false;true;true;true;false];[true;false;false;false;true];[false;true;true;false;true];[false;false;false;true;true]] []) false.
Theorem target_gold0 : FinalOnly 4 1 6 (Bill gold0) FirstOnly.
Proof. exact (reachable 4 1 6 (Bill gold0) FirstOnly eq_refl). Qed.
Definition rules_gold0 (i x : nat) : bool := nth x (nth i [[false;true;true;false;true;false];[false;true;false;true;true;false];[false;false;true;false;false;true];[false;false;false;true;false;true];[false;false;false;false;true;true]] []) false.
Theorem book_gold0 : Row 4 1 6 (Bill gold0) FirstOnly 5 0 5 rules_gold0.
Proof. exact (check_row 4 1 6 (Bill gold0) FirstOnly target_gold0 5 0 5 rules_gold0 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity)). Qed.
Definition trail_blue_to_gold_0 (i : nat) : nat := nth i [3;4;0;1;2;5] 0.
Theorem move_blue_to_gold_0 : Lost 5 4 1 blue0 4 1 gold0 1 trail_blue_to_gold_0.
Proof. exact (counter 5 4 1 blue0 4 1 gold0 1 trail_blue_to_gold_0 ltac:(vm_compute;lia) eq_refl eq_refl). Qed.
Definition trail_gold_to_blue_0 (i : nat) : nat := nth i [1;5;0;2;3;4] 0.
Theorem move_gold_to_blue_0 : Lost 5 4 1 gold0 4 1 blue0 1 trail_gold_to_blue_0.
Proof. exact (counter 5 4 1 gold0 4 1 blue0 1 trail_gold_to_blue_0 ltac:(vm_compute;lia) eq_refl eq_refl). Qed.
Theorem cell_0_0 : Tally 5 (cell 5 4 1 blue0 4 1 gold0 false false)=348.
Proof. exact (counted 5 4 1 blue0 4 1 gold0 false false 348 ltac:(vm_compute;reflexivity)). Qed.
Theorem cell_0_1 : Tally 5 (cell 5 4 1 blue0 4 1 gold0 true false)=24.
Proof. exact (counted 5 4 1 blue0 4 1 gold0 true false 24 ltac:(vm_compute;reflexivity)). Qed.
Theorem cell_0_2 : Tally 5 (cell 5 4 1 blue0 4 1 gold0 false true)=24.
Proof. exact (counted 5 4 1 blue0 4 1 gold0 false true 24 ltac:(vm_compute;reflexivity)). Qed.
Theorem cell_0_3 : Tally 5 (cell 5 4 1 blue0 4 1 gold0 true true)=324.
Proof. exact (counted 5 4 1 blue0 4 1 gold0 true true 324 ltac:(vm_compute;reflexivity)). Qed.

Definition blue1 (i x : nat) : bool := nth x (nth i [[true;false];[false;true]] []) false.
Theorem target_blue1 : FinalOnly 2 1 3 (Bill blue1) FirstOnly.
Proof. exact (reachable 2 1 3 (Bill blue1) FirstOnly eq_refl). Qed.
Definition rules_blue1 (i x : nat) : bool := nth x (nth i [[false;true;true]] []) false.
Theorem book_blue1 : Row 2 1 3 (Bill blue1) FirstOnly 2 0 1 rules_blue1.
Proof. exact (check_row 2 1 3 (Bill blue1) FirstOnly target_blue1 2 0 1 rules_blue1 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity)). Qed.
Definition gold1 (i x : nat) : bool := nth x (nth i [[true;false];[false;true]] []) false.
Theorem target_gold1 : FinalOnly 2 2 3 (Bill gold1) FirstOnly.
Proof. exact (reachable 2 2 3 (Bill gold1) FirstOnly eq_refl). Qed.
Definition rules_gold1 (i x : nat) : bool := nth x (nth i [] []) false.
Theorem book_gold1 : Row 2 2 3 (Bill gold1) FirstOnly 2 0 0 rules_gold1.
Proof. exact (check_row 2 2 3 (Bill gold1) FirstOnly target_gold1 2 0 0 rules_gold1 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity)). Qed.
Definition map_blue_to_gold_1 (i : nat) : nat := nth i [0;0] 0.
Theorem move_blue_to_gold_1 : NoLoss 2 2 1 blue1 2 2 gold1 map_blue_to_gold_1.
Proof. exact (transfer 2 2 1 blue1 2 2 gold1 map_blue_to_gold_1 eq_refl). Qed.
Definition trail_gold_to_blue_1 (i : nat) : nat := nth i [0;1;2] 0.
Theorem move_gold_to_blue_1 : Lost 2 2 2 gold1 2 1 blue1 0 trail_gold_to_blue_1.
Proof. exact (counter 2 2 2 gold1 2 1 blue1 0 trail_gold_to_blue_1 ltac:(vm_compute;lia) eq_refl eq_refl). Qed.
Theorem cell_1_0 : Tally 2 (cell 2 2 1 blue1 2 2 gold1 false false)=0.
Proof. exact (counted 2 2 1 blue1 2 2 gold1 false false 0 ltac:(vm_compute;reflexivity)). Qed.
Theorem cell_1_1 : Tally 2 (cell 2 2 1 blue1 2 2 gold1 true false)=0.
Proof. exact (counted 2 2 1 blue1 2 2 gold1 true false 0 ltac:(vm_compute;reflexivity)). Qed.
Theorem cell_1_2 : Tally 2 (cell 2 2 1 blue1 2 2 gold1 false true)=2.
Proof. exact (counted 2 2 1 blue1 2 2 gold1 false true 2 ltac:(vm_compute;reflexivity)). Qed.
Theorem cell_1_3 : Tally 2 (cell 2 2 1 blue1 2 2 gold1 true true)=4.
Proof. exact (counted 2 2 1 blue1 2 2 gold1 true true 4 ltac:(vm_compute;reflexivity)). Qed.

Definition blue2 (i x : nat) : bool := nth x (nth i [[true;false];[false;true]] []) false.
Theorem target_blue2 : FinalOnly 2 1 3 (Bill blue2) FirstOnly.
Proof. exact (reachable 2 1 3 (Bill blue2) FirstOnly eq_refl). Qed.
Definition rules_blue2 (i x : nat) : bool := nth x (nth i [[false;true;true]] []) false.
Theorem book_blue2 : Row 2 1 3 (Bill blue2) FirstOnly 2 0 1 rules_blue2.
Proof. exact (check_row 2 1 3 (Bill blue2) FirstOnly target_blue2 2 0 1 rules_blue2 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity)). Qed.
Definition gold2 (i x : nat) : bool := nth x (nth i [[true;false];[false;true];[false;false]] []) false.
Theorem target_gold2 : FinalOnly 3 1 3 (Bill gold2) FirstOnly.
Proof. exact (reachable 3 1 3 (Bill gold2) FirstOnly eq_refl). Qed.
Definition rules_gold2 (i x : nat) : bool := nth x (nth i [] []) false.
Theorem book_gold2 : Row 3 1 3 (Bill gold2) FirstOnly 2 0 0 rules_gold2.
Proof. exact (check_row 3 1 3 (Bill gold2) FirstOnly target_gold2 2 0 0 rules_gold2 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity)). Qed.
Definition map_blue_to_gold_2 (i : nat) : nat := nth i [0;1] 0.
Theorem move_blue_to_gold_2 : NoLoss 2 2 1 blue2 3 1 gold2 map_blue_to_gold_2.
Proof. exact (transfer 2 2 1 blue2 3 1 gold2 map_blue_to_gold_2 eq_refl). Qed.
Definition trail_gold_to_blue_2 (i : nat) : nat := nth i [0;1;2] 0.
Theorem move_gold_to_blue_2 : Lost 2 3 1 gold2 2 1 blue2 2 trail_gold_to_blue_2.
Proof. exact (counter 2 3 1 gold2 2 1 blue2 2 trail_gold_to_blue_2 ltac:(vm_compute;lia) eq_refl eq_refl). Qed.
Theorem cell_2_0 : Tally 2 (cell 2 2 1 blue2 3 1 gold2 false false)=0.
Proof. exact (counted 2 2 1 blue2 3 1 gold2 false false 0 ltac:(vm_compute;reflexivity)). Qed.
Theorem cell_2_1 : Tally 2 (cell 2 2 1 blue2 3 1 gold2 true false)=0.
Proof. exact (counted 2 2 1 blue2 3 1 gold2 true false 0 ltac:(vm_compute;reflexivity)). Qed.
Theorem cell_2_2 : Tally 2 (cell 2 2 1 blue2 3 1 gold2 false true)=2.
Proof. exact (counted 2 2 1 blue2 3 1 gold2 false true 2 ltac:(vm_compute;reflexivity)). Qed.
Theorem cell_2_3 : Tally 2 (cell 2 2 1 blue2 3 1 gold2 true true)=4.
Proof. exact (counted 2 2 1 blue2 3 1 gold2 true true 4 ltac:(vm_compute;reflexivity)). Qed.

Definition blue3 (i x : nat) : bool := nth x (nth i [[true;false];[false;true]] []) false.
Theorem target_blue3 : FinalOnly 2 1 3 (Bill blue3) FirstOnly.
Proof. exact (reachable 2 1 3 (Bill blue3) FirstOnly eq_refl). Qed.
Definition rules_blue3 (i x : nat) : bool := nth x (nth i [[false;true;true]] []) false.
Theorem book_blue3 : Row 2 1 3 (Bill blue3) FirstOnly 2 0 1 rules_blue3.
Proof. exact (check_row 2 1 3 (Bill blue3) FirstOnly target_blue3 2 0 1 rules_blue3 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity)). Qed.
Definition gold3 (i x : nat) : bool := nth x (nth i [[false;true];[true;false]] []) false.
Theorem target_gold3 : FinalOnly 2 1 3 (Bill gold3) FirstOnly.
Proof. exact (reachable 2 1 3 (Bill gold3) FirstOnly eq_refl). Qed.
Definition rules_gold3 (i x : nat) : bool := nth x (nth i [[false;true;true]] []) false.
Theorem book_gold3 : Row 2 1 3 (Bill gold3) FirstOnly 2 0 1 rules_gold3.
Proof. exact (check_row 2 1 3 (Bill gold3) FirstOnly target_gold3 2 0 1 rules_gold3 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity)). Qed.
Definition map_blue_to_gold_3 (i : nat) : nat := nth i [1;0] 0.
Theorem move_blue_to_gold_3 : NoLoss 2 2 1 blue3 2 1 gold3 map_blue_to_gold_3.
Proof. exact (transfer 2 2 1 blue3 2 1 gold3 map_blue_to_gold_3 eq_refl). Qed.
Definition map_gold_to_blue_3 (i : nat) : nat := nth i [1;0] 0.
Theorem move_gold_to_blue_3 : NoLoss 2 2 1 gold3 2 1 blue3 map_gold_to_blue_3.
Proof. exact (transfer 2 2 1 gold3 2 1 blue3 map_gold_to_blue_3 eq_refl). Qed.
Theorem cell_3_0 : Tally 2 (cell 2 2 1 blue3 2 1 gold3 false false)=2.
Proof. exact (counted 2 2 1 blue3 2 1 gold3 false false 2 ltac:(vm_compute;reflexivity)). Qed.
Theorem cell_3_1 : Tally 2 (cell 2 2 1 blue3 2 1 gold3 true false)=0.
Proof. exact (counted 2 2 1 blue3 2 1 gold3 true false 0 ltac:(vm_compute;reflexivity)). Qed.
Theorem cell_3_2 : Tally 2 (cell 2 2 1 blue3 2 1 gold3 false true)=0.
Proof. exact (counted 2 2 1 blue3 2 1 gold3 false true 0 ltac:(vm_compute;reflexivity)). Qed.
Theorem cell_3_3 : Tally 2 (cell 2 2 1 blue3 2 1 gold3 true true)=4.
Proof. exact (counted 2 2 1 blue3 2 1 gold3 true true 4 ltac:(vm_compute;reflexivity)). Qed.

Definition blue4 (i x : nat) : bool := nth x (nth i [] []) false.
Theorem target_blue4 : FinalOnly 0 0 1 (Bill blue4) FirstOnly.
Proof. exact (reachable 0 0 1 (Bill blue4) FirstOnly eq_refl). Qed.
Definition rules_blue4 (i x : nat) : bool := nth x (nth i [] []) false.
Theorem book_blue4 : Row 0 0 1 (Bill blue4) FirstOnly 0 0 0 rules_blue4.
Proof. exact (check_row 0 0 1 (Bill blue4) FirstOnly target_blue4 0 0 0 rules_blue4 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity)). Qed.
Definition gold4 (i x : nat) : bool := nth x (nth i [] []) false.
Theorem target_gold4 : FinalOnly 0 1 1 (Bill gold4) FirstOnly.
Proof. exact (reachable 0 1 1 (Bill gold4) FirstOnly eq_refl). Qed.
Definition rules_gold4 (i x : nat) : bool := nth x (nth i [] []) false.
Theorem book_gold4 : Row 0 1 1 (Bill gold4) FirstOnly 0 0 0 rules_gold4.
Proof. exact (check_row 0 1 1 (Bill gold4) FirstOnly target_gold4 0 0 0 rules_gold4 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity)). Qed.
Definition map_blue_to_gold_4 (i : nat) : nat := nth i [0] 0.
Theorem move_blue_to_gold_4 : NoLoss 0 0 0 blue4 0 1 gold4 map_blue_to_gold_4.
Proof. exact (transfer 0 0 0 blue4 0 1 gold4 map_blue_to_gold_4 eq_refl). Qed.
Definition map_gold_to_blue_4 (i : nat) : nat := nth i [0] 0.
Theorem move_gold_to_blue_4 : NoLoss 0 0 1 gold4 0 0 blue4 map_gold_to_blue_4.
Proof. exact (transfer 0 0 1 gold4 0 0 blue4 map_gold_to_blue_4 eq_refl). Qed.
Theorem cell_4_0 : Tally 0 (cell 0 0 0 blue4 0 1 gold4 false false)=0.
Proof. exact (counted 0 0 0 blue4 0 1 gold4 false false 0 ltac:(vm_compute;reflexivity)). Qed.
Theorem cell_4_1 : Tally 0 (cell 0 0 0 blue4 0 1 gold4 true false)=0.
Proof. exact (counted 0 0 0 blue4 0 1 gold4 true false 0 ltac:(vm_compute;reflexivity)). Qed.
Theorem cell_4_2 : Tally 0 (cell 0 0 0 blue4 0 1 gold4 false true)=0.
Proof. exact (counted 0 0 0 blue4 0 1 gold4 false true 0 ltac:(vm_compute;reflexivity)). Qed.
Theorem cell_4_3 : Tally 0 (cell 0 0 0 blue4 0 1 gold4 true true)=1.
Proof. exact (counted 0 0 0 blue4 0 1 gold4 true true 1 ltac:(vm_compute;reflexivity)). Qed.

Definition blue5 (i x : nat) : bool := nth x (nth i [[false;true]] []) false.
Theorem target_blue5 : FinalOnly 1 0 3 (Bill blue5) FirstOnly.
Proof. exact (reachable 1 0 3 (Bill blue5) FirstOnly eq_refl). Qed.
Definition rules_blue5 (i x : nat) : bool := nth x (nth i [[false;true;false];[false;false;true]] []) false.
Theorem book_blue5 : Row 1 0 3 (Bill blue5) FirstOnly 2 0 2 rules_blue5.
Proof. exact (check_row 1 0 3 (Bill blue5) FirstOnly target_blue5 2 0 2 rules_blue5 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity)). Qed.
Definition gold5 (i x : nat) : bool := nth x (nth i [[false;true]] []) false.
Theorem target_gold5 : FinalOnly 1 1 3 (Bill gold5) FirstOnly.
Proof. exact (reachable 1 1 3 (Bill gold5) FirstOnly eq_refl). Qed.
Definition rules_gold5 (i x : nat) : bool := nth x (nth i [[false;false;true]] []) false.
Theorem book_gold5 : Row 1 1 3 (Bill gold5) FirstOnly 2 0 1 rules_gold5.
Proof. exact (check_row 1 1 3 (Bill gold5) FirstOnly target_gold5 2 0 1 rules_gold5 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity)). Qed.
Definition map_blue_to_gold_5 (i : nat) : nat := nth i [0] 0.
Theorem move_blue_to_gold_5 : NoLoss 2 1 0 blue5 1 1 gold5 map_blue_to_gold_5.
Proof. exact (transfer 2 1 0 blue5 1 1 gold5 map_blue_to_gold_5 eq_refl). Qed.
Definition trail_gold_to_blue_5 (i : nat) : nat := nth i [2;0;1] 0.
Theorem move_gold_to_blue_5 : Lost 2 1 1 gold5 1 0 blue5 0 trail_gold_to_blue_5.
Proof. exact (counter 2 1 1 gold5 1 0 blue5 0 trail_gold_to_blue_5 ltac:(vm_compute;lia) eq_refl eq_refl). Qed.
Theorem cell_5_0 : Tally 2 (cell 2 1 0 blue5 1 1 gold5 false false)=3.
Proof. exact (counted 2 1 0 blue5 1 1 gold5 false false 3 ltac:(vm_compute;reflexivity)). Qed.
Theorem cell_5_1 : Tally 2 (cell 2 1 0 blue5 1 1 gold5 true false)=0.
Proof. exact (counted 2 1 0 blue5 1 1 gold5 true false 0 ltac:(vm_compute;reflexivity)). Qed.
Theorem cell_5_2 : Tally 2 (cell 2 1 0 blue5 1 1 gold5 false true)=1.
Proof. exact (counted 2 1 0 blue5 1 1 gold5 false true 1 ltac:(vm_compute;reflexivity)). Qed.
Theorem cell_5_3 : Tally 2 (cell 2 1 0 blue5 1 1 gold5 true true)=2.
Proof. exact (counted 2 1 0 blue5 1 1 gold5 true true 2 ltac:(vm_compute;reflexivity)). Qed.

Definition blue6 (i x : nat) : bool := nth x (nth i [[true;true;false];[true;false;true];[false;true;true]] []) false.
Theorem target_blue6 : FinalOnly 3 2 4 (Bill blue6) FirstOnly.
Proof. exact (reachable 3 2 4 (Bill blue6) FirstOnly eq_refl). Qed.
Definition rules_blue6 (i x : nat) : bool := nth x (nth i [[false;true;true;true]] []) false.
Theorem book_blue6 : Row 3 2 4 (Bill blue6) FirstOnly 3 0 1 rules_blue6.
Proof. exact (check_row 3 2 4 (Bill blue6) FirstOnly target_blue6 3 0 1 rules_blue6 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity)). Qed.
Definition gold6 (i x : nat) : bool := nth x (nth i [[true;true;false];[true;false;true];[false;true;true]] []) false.
Theorem target_gold6 : FinalOnly 3 1 4 (Bill gold6) FirstOnly.
Proof. exact (reachable 3 1 4 (Bill gold6) FirstOnly eq_refl). Qed.
Definition rules_gold6 (i x : nat) : bool := nth x (nth i [[false;true;true;false];[false;true;false;true];[false;false;true;true]] []) false.
Theorem book_gold6 : Row 3 1 4 (Bill gold6) FirstOnly 3 0 3 rules_gold6.
Proof. exact (check_row 3 1 4 (Bill gold6) FirstOnly target_gold6 3 0 3 rules_gold6 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity)). Qed.
Definition trail_blue_to_gold_6 (i : nat) : nat := nth i [1;0;2;3] 0.
Theorem move_blue_to_gold_6 : Lost 3 3 2 blue6 3 1 gold6 0 trail_blue_to_gold_6.
Proof. exact (counter 3 3 2 blue6 3 1 gold6 0 trail_blue_to_gold_6 ltac:(vm_compute;lia) eq_refl eq_refl). Qed.
Definition map_gold_to_blue_6 (i : nat) : nat := nth i [0;0;1] 0.
Theorem move_gold_to_blue_6 : NoLoss 3 3 1 gold6 3 2 blue6 map_gold_to_blue_6.
Proof. exact (transfer 3 3 1 gold6 3 2 blue6 map_gold_to_blue_6 eq_refl). Qed.
Theorem cell_6_0 : Tally 3 (cell 3 3 2 blue6 3 1 gold6 false false)=6.
Proof. exact (counted 3 3 2 blue6 3 1 gold6 false false 6 ltac:(vm_compute;reflexivity)). Qed.
Theorem cell_6_1 : Tally 3 (cell 3 3 2 blue6 3 1 gold6 true false)=6.
Proof. exact (counted 3 3 2 blue6 3 1 gold6 true false 6 ltac:(vm_compute;reflexivity)). Qed.
Theorem cell_6_2 : Tally 3 (cell 3 3 2 blue6 3 1 gold6 false true)=0.
Proof. exact (counted 3 3 2 blue6 3 1 gold6 false true 0 ltac:(vm_compute;reflexivity)). Qed.
Theorem cell_6_3 : Tally 3 (cell 3 3 2 blue6 3 1 gold6 true true)=12.
Proof. exact (counted 3 3 2 blue6 3 1 gold6 true true 12 ltac:(vm_compute;reflexivity)). Qed.

Definition blue7 (i x : nat) : bool := nth x (nth i [[true;false;false];[false;true;false];[false;false;true]] []) false.
Theorem target_blue7 : FinalOnly 3 1 4 (Bill blue7) FirstOnly.
Proof. exact (reachable 3 1 4 (Bill blue7) FirstOnly eq_refl). Qed.
Definition rules_blue7 (i x : nat) : bool := nth x (nth i [[false;true;true;true]] []) false.
Theorem book_blue7 : Row 3 1 4 (Bill blue7) FirstOnly 3 0 1 rules_blue7.
Proof. exact (check_row 3 1 4 (Bill blue7) FirstOnly target_blue7 3 0 1 rules_blue7 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity)). Qed.
Definition gold7 (i x : nat) : bool := nth x (nth i [[true;false;false];[false;true;false];[false;false;true]] []) false.
Theorem target_gold7 : FinalOnly 3 2 4 (Bill gold7) FirstOnly.
Proof. exact (reachable 3 2 4 (Bill gold7) FirstOnly eq_refl). Qed.
Definition rules_gold7 (i x : nat) : bool := nth x (nth i [] []) false.
Theorem book_gold7 : Row 3 2 4 (Bill gold7) FirstOnly 3 0 0 rules_gold7.
Proof. exact (check_row 3 2 4 (Bill gold7) FirstOnly target_gold7 3 0 0 rules_gold7 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity)). Qed.
Definition map_blue_to_gold_7 (i : nat) : nat := nth i [0;0;0] 0.
Theorem move_blue_to_gold_7 : NoLoss 3 3 1 blue7 3 2 gold7 map_blue_to_gold_7.
Proof. exact (transfer 3 3 1 blue7 3 2 gold7 map_blue_to_gold_7 eq_refl). Qed.
Definition trail_gold_to_blue_7 (i : nat) : nat := nth i [0;1;2;3] 0.
Theorem move_gold_to_blue_7 : Lost 3 3 2 gold7 3 1 blue7 0 trail_gold_to_blue_7.
Proof. exact (counter 3 3 2 gold7 3 1 blue7 0 trail_gold_to_blue_7 ltac:(vm_compute;lia) eq_refl eq_refl). Qed.
Theorem cell_7_0 : Tally 3 (cell 3 3 1 blue7 3 2 gold7 false false)=0.
Proof. exact (counted 3 3 1 blue7 3 2 gold7 false false 0 ltac:(vm_compute;reflexivity)). Qed.
Theorem cell_7_1 : Tally 3 (cell 3 3 1 blue7 3 2 gold7 true false)=0.
Proof. exact (counted 3 3 1 blue7 3 2 gold7 true false 0 ltac:(vm_compute;reflexivity)). Qed.
Theorem cell_7_2 : Tally 3 (cell 3 3 1 blue7 3 2 gold7 false true)=6.
Proof. exact (counted 3 3 1 blue7 3 2 gold7 false true 6 ltac:(vm_compute;reflexivity)). Qed.
Theorem cell_7_3 : Tally 3 (cell 3 3 1 blue7 3 2 gold7 true true)=18.
Proof. exact (counted 3 3 1 blue7 3 2 gold7 true true 18 ltac:(vm_compute;reflexivity)). Qed.

Definition blue8 (i x : nat) : bool := nth x (nth i [[true;true];[true;false]] []) false.
Theorem target_blue8 : FinalOnly 2 2 3 (Bill blue8) FirstOnly.
Proof. exact (reachable 2 2 3 (Bill blue8) FirstOnly eq_refl). Qed.
Definition rules_blue8 (i x : nat) : bool := nth x (nth i [[false;true;false]] []) false.
Theorem book_blue8 : Row 2 2 3 (Bill blue8) FirstOnly 2 0 1 rules_blue8.
Proof. exact (check_row 2 2 3 (Bill blue8) FirstOnly target_blue8 2 0 1 rules_blue8 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity)). Qed.
Definition gold8 (i x : nat) : bool := nth x (nth i [] []) false.
Theorem target_gold8 : FinalOnly 0 0 3 (Bill gold8) FirstOnly.
Proof. exact (reachable 0 0 3 (Bill gold8) FirstOnly eq_refl). Qed.
Definition rules_gold8 (i x : nat) : bool := nth x (nth i [[false;true;false];[false;false;true]] []) false.
Theorem book_gold8 : Row 0 0 3 (Bill gold8) FirstOnly 2 0 2 rules_gold8.
Proof. exact (check_row 0 0 3 (Bill gold8) FirstOnly target_gold8 2 0 2 rules_gold8 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity)). Qed.
Definition trail_blue_to_gold_8 (i : nat) : nat := nth i [1;0;2] 0.
Theorem move_blue_to_gold_8 : Lost 2 2 2 blue8 0 0 gold8 0 trail_blue_to_gold_8.
Proof. exact (counter 2 2 2 blue8 0 0 gold8 0 trail_blue_to_gold_8 ltac:(vm_compute;lia) eq_refl eq_refl). Qed.
Definition map_gold_to_blue_8 (i : nat) : nat := nth i [0] 0.
Theorem move_gold_to_blue_8 : NoLoss 2 0 0 gold8 2 2 blue8 map_gold_to_blue_8.
Proof. exact (transfer 2 0 0 gold8 2 2 blue8 map_gold_to_blue_8 eq_refl). Qed.
Theorem cell_8_0 : Tally 2 (cell 2 2 2 blue8 0 0 gold8 false false)=3.
Proof. exact (counted 2 2 2 blue8 0 0 gold8 false false 3 ltac:(vm_compute;reflexivity)). Qed.
Theorem cell_8_1 : Tally 2 (cell 2 2 2 blue8 0 0 gold8 true false)=1.
Proof. exact (counted 2 2 2 blue8 0 0 gold8 true false 1 ltac:(vm_compute;reflexivity)). Qed.
Theorem cell_8_2 : Tally 2 (cell 2 2 2 blue8 0 0 gold8 false true)=0.
Proof. exact (counted 2 2 2 blue8 0 0 gold8 false true 0 ltac:(vm_compute;reflexivity)). Qed.
Theorem cell_8_3 : Tally 2 (cell 2 2 2 blue8 0 0 gold8 true true)=2.
Proof. exact (counted 2 2 2 blue8 0 0 gold8 true true 2 ltac:(vm_compute;reflexivity)). Qed.

Definition blue9 (i x : nat) : bool := nth x (nth i [[true;false;true];[false;false;true];[false;false;true];[false;true;true]] []) false.
Theorem target_blue9 : FinalOnly 4 2 4 (Bill blue9) FirstOnly.
Proof. exact (reachable 4 2 4 (Bill blue9) FirstOnly eq_refl). Qed.
Definition rules_blue9 (i x : nat) : bool := nth x (nth i [[false;false;false;true]] []) false.
Theorem book_blue9 : Row 4 2 4 (Bill blue9) FirstOnly 3 0 1 rules_blue9.
Proof. exact (check_row 4 2 4 (Bill blue9) FirstOnly target_blue9 3 0 1 rules_blue9 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity)). Qed.
Definition gold9 (i x : nat) : bool := nth x (nth i [[true;false;true];[true;false;true];[false;true;true];[false;true;true]] []) false.
Theorem target_gold9 : FinalOnly 4 2 4 (Bill gold9) FirstOnly.
Proof. exact (reachable 4 2 4 (Bill gold9) FirstOnly eq_refl). Qed.
Definition rules_gold9 (i x : nat) : bool := nth x (nth i [[false;false;false;true]] []) false.
Theorem book_gold9 : Row 4 2 4 (Bill gold9) FirstOnly 3 0 1 rules_gold9.
Proof. exact (check_row 4 2 4 (Bill gold9) FirstOnly target_gold9 3 0 1 rules_gold9 ltac:(lia) eq_refl ltac:(vm_compute;reflexivity)). Qed.
Definition map_blue_to_gold_9 (i : nat) : nat := nth i [1;1;1;1;1;1] 0.
Theorem move_blue_to_gold_9 : NoLoss 3 4 2 blue9 4 2 gold9 map_blue_to_gold_9.
Proof. exact (transfer 3 4 2 blue9 4 2 gold9 map_blue_to_gold_9 eq_refl). Qed.
Definition map_gold_to_blue_9 (i : nat) : nat := nth i [0;0;0;0;0;0] 0.
Theorem move_gold_to_blue_9 : NoLoss 3 4 2 gold9 4 2 blue9 map_gold_to_blue_9.
Proof. exact (transfer 3 4 2 gold9 4 2 blue9 map_gold_to_blue_9 eq_refl). Qed.
Theorem cell_9_0 : Tally 3 (cell 3 4 2 blue9 4 2 gold9 false false)=12.
Proof. exact (counted 3 4 2 blue9 4 2 gold9 false false 12 ltac:(vm_compute;reflexivity)). Qed.
Theorem cell_9_1 : Tally 3 (cell 3 4 2 blue9 4 2 gold9 true false)=0.
Proof. exact (counted 3 4 2 blue9 4 2 gold9 true false 0 ltac:(vm_compute;reflexivity)). Qed.
Theorem cell_9_2 : Tally 3 (cell 3 4 2 blue9 4 2 gold9 false true)=0.
Proof. exact (counted 3 4 2 blue9 4 2 gold9 false true 0 ltac:(vm_compute;reflexivity)). Qed.
Theorem cell_9_3 : Tally 3 (cell 3 4 2 blue9 4 2 gold9 true true)=12.
Proof. exact (counted 3 4 2 blue9 4 2 gold9 true true 12 ltac:(vm_compute;reflexivity)). Qed.
