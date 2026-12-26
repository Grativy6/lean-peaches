From Stdlib Require Import Arith Bool Lia List.
Import ListNotations.
Require Import RunNames LineItems EveryQuote DecisionTime AllPairs BeforeGroups.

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

Theorem minimum t k m d f (ok:FinalOnly t k m d f) w
    (upper:forall i,i<m -> f i=true -> forall s,PrimeGroup t k m d f i s -> size m s<=w)
    (low:w=0 \/ exists i s,i<m /\ f i=true /\ PrimeGroup t k m d f i s /\ size m s=w) :
    forall p, ExactWidth t k m d f p <-> w<=p.
Proof.
  intro p. split.
  - intro good. destruct low as [z|[i [s [hi [on [core num]]]]]];[lia|].
    rewrite <- num. exact (proj1 (depth_law _ _ _ _ _ _ ok) good i hi on s core).
  - intro l. apply (proj2 (depth_law _ _ _ _ _ _ ok)).
    intros i hi on s core. exact (Nat.le_trans _ _ _ (upper i hi on s core) l).
Qed.

Definition Example t k m d f i s (r:View) :=
  let p := Avoid m f i s in
  (forall x,x<m -> r x=p x) /\ Order m p /\ ~EarlierOne m p i s /\ ~Ends t k m d p f /\
  (forall j,j<m -> f j=true -> forall a,Group m f a -> Required t k m d f j a ->
    ~EarlierOne m p j a -> j=i /\ (forall x,x<m -> a x=s x)).

Theorem example_rule t k m d f i s
    (z:Focus t k m d f i) (u:PrimeGroup t k m d f i s) (r:View)
    (v:allTests m (fun x => sameN (r x) (Avoid m f i s x))=true) :
    Example t k m d f i s r.
Proof.
  destruct (BeforeGroups.avoid_law _ _ _ _ _ _ _ z (proj1 u)) as [ord [miss _]].
  split;[intros x hx;apply Nat.eqb_eq;exact (proj1 (allTests_iff _ _) v x hx)|].
  split;[assumption|]. split;[assumption|].
  split;[exact (removal_law _ _ _ _ _ _ _ z u)|].
  intros j hj on a valid need fail.
  exact (one_law _ _ _ _ _ _ _ _ _ z u hj on valid need fail).
Qed.

Definition PrivateTest t k m d f i (s:Mark) j a :=
  j<m /\ s j=true /\ Alone t k m d f i a /\ Accept t d j a /\
  (forall x,x<m -> s x=true -> Accept t d x a -> x=j).
Definition privateOK t k m d (f:Mark) i (s:Mark) j a :=
  (size t a<=?k) && (Reads t d i a && (Reads t d j a &&
    allTests m (fun x => negb (Reads t d x a) || ((sameN i x || negb (f x)) && (sameN x j || negb (s x)))))).
Theorem exhibit t k m d f i s j a
    (l:j<m) (on:s j=true) (v:privateOK t k m d f i s j a=true) :
    PrivateTest t k m d f i s j a.
Proof.
  unfold privateOK in v. rewrite !Bool.andb_true_iff in v.
  destruct v as [small [ok [yes all]]]. rewrite allTests_iff in all.
  assert (ir:forall x,x<m -> Accept t d x a -> ((i=x \/ f x=false) /\ (x=j \/ s x=false))).
  { intros x hx p. pose proof (proj2 (read_law _ _ _ _) p) as y.
    unfold eqB,lit in y. specialize (all x hx). rewrite y in all. cbn [negb orb] in all.
    unfold sameN in all. rewrite Bool.andb_true_iff,!Bool.orb_true_iff,!Nat.eqb_eq,!Bool.negb_true_iff in all.
    exact all. }
  split;[exact l|]. split;[exact on|]. split.
  - split;[apply Nat.leb_le;exact small|]. split;[exact (proj1 (read_law _ _ _ _) ok)|].
    intros x hx diff p. destruct (proj1 (ir x hx p)) as [e|e];[contradiction|exact e].
  - split;[exact (proj1 (read_law _ _ _ _) yes)|].
    intros x hx marked p. destruct (proj2 (ir x hx p)) as [e|e];[exact e|congruence].
Qed.

Definition raw0 (i x : nat) : bool := nth x (nth i [[false;true;true;true];[true;false;true;true];[true;true;false;false];[false;false;true;true];[false;true;true;false]] []) false.
Definition keep0 (i : nat) : bool := nth i [false;false;true;true;false] false.
Theorem report_0 : FinalOnly 4 1 5 raw0 keep0.
Proof. exact (reachable 4 1 5 raw0 keep0 eq_refl). Qed.
Definition groups0_2 (i x : nat) : bool := nth x (nth i [] []) false.
Theorem row_0_2 : Row 4 1 5 raw0 keep0 2 2 0 groups0_2.
Proof. exact (check_row 4 1 5 raw0 keep0 report_0 2 2 0 groups0_2 ltac:(lia) eq_refl eq_refl). Qed.
Definition groups0_3 (i x : nat) : bool := nth x (nth i [[true;true;false;false;false];[false;true;false;false;true]] []) false.
Theorem row_0_3 : Row 4 1 5 raw0 keep0 2 3 2 groups0_3.
Proof. exact (check_row 4 1 5 raw0 keep0 report_0 2 3 2 groups0_3 ltac:(lia) eq_refl eq_refl). Qed.
Definition rank0_3_0 (i : nat) : nat := nth i [2;3;4;1;0] 0.
Theorem foil_0_3_0 : Example 4 1 5 raw0 keep0 3 (groups0_3 0) rank0_3_0.
Proof. exact (example_rule 4 1 5 raw0 keep0 3 (groups0_3 0) (conj report_0 (@conj (ltN 3 5) (eqB (keep0 3) lit) ltac:(unfold ltN;lia) eq_refl)) (proj1 (proj1 row_0_3 0 ltac:(lia))) rank0_3_0 eq_refl). Qed.
Definition test0_3_0_0 (i : nat) : bool := nth i [true;false;false;false] false.
Theorem item_0_3_0_0 : PrivateTest 4 1 5 raw0 keep0 3 (groups0_3 0) 0 test0_3_0_0.
Proof. exact (exhibit 4 1 5 raw0 keep0 3 (groups0_3 0) 0 test0_3_0_0 ltac:(lia) eq_refl eq_refl). Qed.
Definition test0_3_0_1 (i : nat) : bool := nth i [false;true;false;false] false.
Theorem item_0_3_0_1 : PrivateTest 4 1 5 raw0 keep0 3 (groups0_3 0) 1 test0_3_0_1.
Proof. exact (exhibit 4 1 5 raw0 keep0 3 (groups0_3 0) 1 test0_3_0_1 ltac:(lia) eq_refl eq_refl). Qed.
Definition rank0_3_1 (i : nat) : nat := nth i [0;2;4;1;3] 0.
Theorem foil_0_3_1 : Example 4 1 5 raw0 keep0 3 (groups0_3 1) rank0_3_1.
Proof. exact (example_rule 4 1 5 raw0 keep0 3 (groups0_3 1) (conj report_0 (@conj (ltN 3 5) (eqB (keep0 3) lit) ltac:(unfold ltN;lia) eq_refl)) (proj1 (proj1 row_0_3 1 ltac:(lia))) rank0_3_1 eq_refl). Qed.
Definition test0_3_1_1 (i : nat) : bool := nth i [false;true;false;false] false.
Theorem item_0_3_1_1 : PrivateTest 4 1 5 raw0 keep0 3 (groups0_3 1) 1 test0_3_1_1.
Proof. exact (exhibit 4 1 5 raw0 keep0 3 (groups0_3 1) 1 test0_3_1_1 ltac:(lia) eq_refl eq_refl). Qed.
Definition test0_3_1_4 (i : nat) : bool := nth i [true;false;false;false] false.
Theorem item_0_3_1_4 : PrivateTest 4 1 5 raw0 keep0 3 (groups0_3 1) 4 test0_3_1_4.
Proof. exact (exhibit 4 1 5 raw0 keep0 3 (groups0_3 1) 4 test0_3_1_4 ltac:(lia) eq_refl eq_refl). Qed.
Theorem width_0 : forall p,ExactWidth 4 1 5 raw0 keep0 p <-> 2<=p.
Proof. apply (minimum 4 1 5 raw0 keep0 report_0 2).
  - intros i hi on s core.
    destruct i as [|i];[discriminate|].
    destruct i as [|i];[discriminate|].
    destruct i as [|i];[destruct (proj2 row_0_2 s core) as [q [a [e l]]];exact l|].
    destruct i as [|i];[destruct (proj2 row_0_3 s core) as [q [a [e l]]];exact l|].
    destruct i as [|i];[discriminate|].
    lia.
  - right. exists 3,(groups0_3 1). split;[lia|]. split;[reflexivity|].
    split;[exact (proj1 (proj1 row_0_3 1 ltac:(lia)))|reflexivity].
Qed.

Definition raw1 (i x : nat) : bool := nth x (nth i [[false;true;true;true];[true;false;true;true];[true;true;false;false];[false;false;true;true];[false;true;true;false]] []) false.
Definition keep1 (i : nat) : bool := nth i [true;true;true;false;false] false.
Theorem report_1 : FinalOnly 4 1 5 raw1 keep1.
Proof. exact (reachable 4 1 5 raw1 keep1 eq_refl). Qed.
Definition groups1_0 (i x : nat) : bool := nth x (nth i [[false;false;false;true;false];[false;false;false;false;true]] []) false.
Theorem row_1_0 : Row 4 1 5 raw1 keep1 1 0 2 groups1_0.
Proof. exact (check_row 4 1 5 raw1 keep1 report_1 1 0 2 groups1_0 ltac:(lia) eq_refl eq_refl). Qed.
Definition rank1_0_0 (i : nat) : nat := nth i [1;3;4;2;0] 0.
Theorem foil_1_0_0 : Example 4 1 5 raw1 keep1 0 (groups1_0 0) rank1_0_0.
Proof. exact (example_rule 4 1 5 raw1 keep1 0 (groups1_0 0) (conj report_1 (@conj (ltN 0 5) (eqB (keep1 0) lit) ltac:(unfold ltN;lia) eq_refl)) (proj1 (proj1 row_1_0 0 ltac:(lia))) rank1_0_0 eq_refl). Qed.
Definition test1_0_0_3 (i : nat) : bool := nth i [true;false;false;false] false.
Theorem item_1_0_0_3 : PrivateTest 4 1 5 raw1 keep1 0 (groups1_0 0) 3 test1_0_0_3.
Proof. exact (exhibit 4 1 5 raw1 keep1 0 (groups1_0 0) 3 test1_0_0_3 ltac:(lia) eq_refl eq_refl). Qed.
Definition rank1_0_1 (i : nat) : nat := nth i [1;3;4;0;2] 0.
Theorem foil_1_0_1 : Example 4 1 5 raw1 keep1 0 (groups1_0 1) rank1_0_1.
Proof. exact (example_rule 4 1 5 raw1 keep1 0 (groups1_0 1) (conj report_1 (@conj (ltN 0 5) (eqB (keep1 0) lit) ltac:(unfold ltN;lia) eq_refl)) (proj1 (proj1 row_1_0 1 ltac:(lia))) rank1_0_1 eq_refl). Qed.
Definition test1_0_1_4 (i : nat) : bool := nth i [true;false;false;false] false.
Theorem item_1_0_1_4 : PrivateTest 4 1 5 raw1 keep1 0 (groups1_0 1) 4 test1_0_1_4.
Proof. exact (exhibit 4 1 5 raw1 keep1 0 (groups1_0 1) 4 test1_0_1_4 ltac:(lia) eq_refl eq_refl). Qed.
Definition groups1_1 (i x : nat) : bool := nth x (nth i [[false;false;false;true;false]] []) false.
Theorem row_1_1 : Row 4 1 5 raw1 keep1 1 1 1 groups1_1.
Proof. exact (check_row 4 1 5 raw1 keep1 report_1 1 1 1 groups1_1 ltac:(lia) eq_refl eq_refl). Qed.
Definition rank1_1_0 (i : nat) : nat := nth i [3;1;4;2;0] 0.
Theorem foil_1_1_0 : Example 4 1 5 raw1 keep1 1 (groups1_1 0) rank1_1_0.
Proof. exact (example_rule 4 1 5 raw1 keep1 1 (groups1_1 0) (conj report_1 (@conj (ltN 1 5) (eqB (keep1 1) lit) ltac:(unfold ltN;lia) eq_refl)) (proj1 (proj1 row_1_1 0 ltac:(lia))) rank1_1_0 eq_refl). Qed.
Definition test1_1_0_3 (i : nat) : bool := nth i [false;true;false;false] false.
Theorem item_1_1_0_3 : PrivateTest 4 1 5 raw1 keep1 1 (groups1_1 0) 3 test1_1_0_3.
Proof. exact (exhibit 4 1 5 raw1 keep1 1 (groups1_1 0) 3 test1_1_0_3 ltac:(lia) eq_refl eq_refl). Qed.
Definition groups1_2 (i x : nat) : bool := nth x (nth i [] []) false.
Theorem row_1_2 : Row 4 1 5 raw1 keep1 1 2 0 groups1_2.
Proof. exact (check_row 4 1 5 raw1 keep1 report_1 1 2 0 groups1_2 ltac:(lia) eq_refl eq_refl). Qed.
Theorem width_1 : forall p,ExactWidth 4 1 5 raw1 keep1 p <-> 1<=p.
Proof. apply (minimum 4 1 5 raw1 keep1 report_1 1).
  - intros i hi on s core.
    destruct i as [|i];[destruct (proj2 row_1_0 s core) as [q [a [e l]]];exact l|].
    destruct i as [|i];[destruct (proj2 row_1_1 s core) as [q [a [e l]]];exact l|].
    destruct i as [|i];[destruct (proj2 row_1_2 s core) as [q [a [e l]]];exact l|].
    destruct i as [|i];[discriminate|].
    destruct i as [|i];[discriminate|].
    lia.
  - right. exists 1,(groups1_1 0). split;[lia|]. split;[reflexivity|].
    split;[exact (proj1 (proj1 row_1_1 0 ltac:(lia)))|reflexivity].
Qed.

Definition raw2 (i x : nat) : bool := nth x (nth i [[false;true;true;true];[true;false;true;true];[true;true;false;false];[false;false;true;true];[false;true;true;false]] []) false.
Definition keep2 (i : nat) : bool := nth i [false;false;true;true;false] false.
Definition absent2 (i : nat) : bool := nth i [true;false;false;true] false.
Theorem report_2 : ~FinalOnly 4 2 5 raw2 keep2.
Proof. exact (lost 4 2 5 raw2 keep2 absent2 4 ltac:(lia) ltac:(apply Nat.leb_le;reflexivity) eq_refl eq_refl). Qed.

Definition raw3 (i x : nat) : bool := nth x (nth i [[false;false];[false;true];[true;false]] []) false.
Definition keep3 (i : nat) : bool := nth i [true;false;false] false.
Theorem report_3 : FinalOnly 2 1 3 raw3 keep3.
Proof. exact (reachable 2 1 3 raw3 keep3 eq_refl). Qed.
Definition groups3_0 (i x : nat) : bool := nth x (nth i [[false;true;true]] []) false.
Theorem row_3_0 : Row 2 1 3 raw3 keep3 2 0 1 groups3_0.
Proof. exact (check_row 2 1 3 raw3 keep3 report_3 2 0 1 groups3_0 ltac:(lia) eq_refl eq_refl). Qed.
Definition rank3_0_0 (i : nat) : nat := nth i [0;1;2] 0.
Theorem foil_3_0_0 : Example 2 1 3 raw3 keep3 0 (groups3_0 0) rank3_0_0.
Proof. exact (example_rule 2 1 3 raw3 keep3 0 (groups3_0 0) (conj report_3 (@conj (ltN 0 3) (eqB (keep3 0) lit) ltac:(unfold ltN;lia) eq_refl)) (proj1 (proj1 row_3_0 0 ltac:(lia))) rank3_0_0 eq_refl). Qed.
Definition test3_0_0_1 (i : nat) : bool := nth i [true;false] false.
Theorem item_3_0_0_1 : PrivateTest 2 1 3 raw3 keep3 0 (groups3_0 0) 1 test3_0_0_1.
Proof. exact (exhibit 2 1 3 raw3 keep3 0 (groups3_0 0) 1 test3_0_0_1 ltac:(lia) eq_refl eq_refl). Qed.
Definition test3_0_0_2 (i : nat) : bool := nth i [false;true] false.
Theorem item_3_0_0_2 : PrivateTest 2 1 3 raw3 keep3 0 (groups3_0 0) 2 test3_0_0_2.
Proof. exact (exhibit 2 1 3 raw3 keep3 0 (groups3_0 0) 2 test3_0_0_2 ltac:(lia) eq_refl eq_refl). Qed.
Theorem width_3 : forall p,ExactWidth 2 1 3 raw3 keep3 p <-> 2<=p.
Proof. apply (minimum 2 1 3 raw3 keep3 report_3 2).
  - intros i hi on s core.
    destruct i as [|i];[destruct (proj2 row_3_0 s core) as [q [a [e l]]];exact l|].
    destruct i as [|i];[discriminate|].
    destruct i as [|i];[discriminate|].
    lia.
  - right. exists 0,(groups3_0 0). split;[lia|]. split;[reflexivity|].
    split;[exact (proj1 (proj1 row_3_0 0 ltac:(lia)))|reflexivity].
Qed.

Definition raw4 (i x : nat) : bool := nth x (nth i [[false;false];[false;true];[true;false]] []) false.
Definition keep4 (i : nat) : bool := nth i [true;false;false] false.
Theorem report_4 : FinalOnly 2 2 3 raw4 keep4.
Proof. exact (reachable 2 2 3 raw4 keep4 eq_refl). Qed.
Definition groups4_0 (i x : nat) : bool := nth x (nth i [] []) false.
Theorem row_4_0 : Row 2 2 3 raw4 keep4 0 0 0 groups4_0.
Proof. exact (check_row 2 2 3 raw4 keep4 report_4 0 0 0 groups4_0 ltac:(lia) eq_refl eq_refl). Qed.
Theorem width_4 : forall p,ExactWidth 2 2 3 raw4 keep4 p <-> 0<=p.
Proof. apply (minimum 2 2 3 raw4 keep4 report_4 0).
  - intros i hi on s core.
    destruct i as [|i];[destruct (proj2 row_4_0 s core) as [q [a [e l]]];exact l|].
    destruct i as [|i];[discriminate|].
    destruct i as [|i];[discriminate|].
    lia.
  - left. reflexivity.
Qed.

Definition raw5 (i x : nat) : bool := nth x (nth i [[false;false;false];[true;false;false];[false;true;false];[false;false;true]] []) false.
Definition keep5 (i : nat) : bool := nth i [true;false;false;false] false.
Theorem report_5 : FinalOnly 3 1 4 raw5 keep5.
Proof. exact (reachable 3 1 4 raw5 keep5 eq_refl). Qed.
Definition groups5_0 (i x : nat) : bool := nth x (nth i [[false;true;true;false];[false;true;false;true];[false;false;true;true]] []) false.
Theorem row_5_0 : Row 3 1 4 raw5 keep5 2 0 3 groups5_0.
Proof. exact (check_row 3 1 4 raw5 keep5 report_5 2 0 3 groups5_0 ltac:(lia) eq_refl eq_refl). Qed.
Definition rank5_0_0 (i : nat) : nat := nth i [1;2;3;0] 0.
Theorem foil_5_0_0 : Example 3 1 4 raw5 keep5 0 (groups5_0 0) rank5_0_0.
Proof. exact (example_rule 3 1 4 raw5 keep5 0 (groups5_0 0) (conj report_5 (@conj (ltN 0 4) (eqB (keep5 0) lit) ltac:(unfold ltN;lia) eq_refl)) (proj1 (proj1 row_5_0 0 ltac:(lia))) rank5_0_0 eq_refl). Qed.
Definition test5_0_0_1 (i : nat) : bool := nth i [false;true;false] false.
Theorem item_5_0_0_1 : PrivateTest 3 1 4 raw5 keep5 0 (groups5_0 0) 1 test5_0_0_1.
Proof. exact (exhibit 3 1 4 raw5 keep5 0 (groups5_0 0) 1 test5_0_0_1 ltac:(lia) eq_refl eq_refl). Qed.
Definition test5_0_0_2 (i : nat) : bool := nth i [true;false;false] false.
Theorem item_5_0_0_2 : PrivateTest 3 1 4 raw5 keep5 0 (groups5_0 0) 2 test5_0_0_2.
Proof. exact (exhibit 3 1 4 raw5 keep5 0 (groups5_0 0) 2 test5_0_0_2 ltac:(lia) eq_refl eq_refl). Qed.
Definition rank5_0_1 (i : nat) : nat := nth i [1;2;0;3] 0.
Theorem foil_5_0_1 : Example 3 1 4 raw5 keep5 0 (groups5_0 1) rank5_0_1.
Proof. exact (example_rule 3 1 4 raw5 keep5 0 (groups5_0 1) (conj report_5 (@conj (ltN 0 4) (eqB (keep5 0) lit) ltac:(unfold ltN;lia) eq_refl)) (proj1 (proj1 row_5_0 1 ltac:(lia))) rank5_0_1 eq_refl). Qed.
Definition test5_0_1_1 (i : nat) : bool := nth i [false;false;true] false.
Theorem item_5_0_1_1 : PrivateTest 3 1 4 raw5 keep5 0 (groups5_0 1) 1 test5_0_1_1.
Proof. exact (exhibit 3 1 4 raw5 keep5 0 (groups5_0 1) 1 test5_0_1_1 ltac:(lia) eq_refl eq_refl). Qed.
Definition test5_0_1_3 (i : nat) : bool := nth i [true;false;false] false.
Theorem item_5_0_1_3 : PrivateTest 3 1 4 raw5 keep5 0 (groups5_0 1) 3 test5_0_1_3.
Proof. exact (exhibit 3 1 4 raw5 keep5 0 (groups5_0 1) 3 test5_0_1_3 ltac:(lia) eq_refl eq_refl). Qed.
Definition rank5_0_2 (i : nat) : nat := nth i [1;0;2;3] 0.
Theorem foil_5_0_2 : Example 3 1 4 raw5 keep5 0 (groups5_0 2) rank5_0_2.
Proof. exact (example_rule 3 1 4 raw5 keep5 0 (groups5_0 2) (conj report_5 (@conj (ltN 0 4) (eqB (keep5 0) lit) ltac:(unfold ltN;lia) eq_refl)) (proj1 (proj1 row_5_0 2 ltac:(lia))) rank5_0_2 eq_refl). Qed.
Definition test5_0_2_2 (i : nat) : bool := nth i [false;false;true] false.
Theorem item_5_0_2_2 : PrivateTest 3 1 4 raw5 keep5 0 (groups5_0 2) 2 test5_0_2_2.
Proof. exact (exhibit 3 1 4 raw5 keep5 0 (groups5_0 2) 2 test5_0_2_2 ltac:(lia) eq_refl eq_refl). Qed.
Definition test5_0_2_3 (i : nat) : bool := nth i [false;true;false] false.
Theorem item_5_0_2_3 : PrivateTest 3 1 4 raw5 keep5 0 (groups5_0 2) 3 test5_0_2_3.
Proof. exact (exhibit 3 1 4 raw5 keep5 0 (groups5_0 2) 3 test5_0_2_3 ltac:(lia) eq_refl eq_refl). Qed.
Theorem width_5 : forall p,ExactWidth 3 1 4 raw5 keep5 p <-> 2<=p.
Proof. apply (minimum 3 1 4 raw5 keep5 report_5 2).
  - intros i hi on s core.
    destruct i as [|i];[destruct (proj2 row_5_0 s core) as [q [a [e l]]];exact l|].
    destruct i as [|i];[discriminate|].
    destruct i as [|i];[discriminate|].
    destruct i as [|i];[discriminate|].
    lia.
  - right. exists 0,(groups5_0 2). split;[lia|]. split;[reflexivity|].
    split;[exact (proj1 (proj1 row_5_0 2 ltac:(lia)))|reflexivity].
Qed.

Definition raw6 (i x : nat) : bool := nth x (nth i [[false;false;false];[true;false;false];[false;true;false];[false;false;true]] []) false.
Definition keep6 (i : nat) : bool := nth i [true;false;false;false] false.
Theorem report_6 : FinalOnly 3 2 4 raw6 keep6.
Proof. exact (reachable 3 2 4 raw6 keep6 eq_refl). Qed.
Definition groups6_0 (i x : nat) : bool := nth x (nth i [[false;true;true;true]] []) false.
Theorem row_6_0 : Row 3 2 4 raw6 keep6 3 0 1 groups6_0.
Proof. exact (check_row 3 2 4 raw6 keep6 report_6 3 0 1 groups6_0 ltac:(lia) eq_refl eq_refl). Qed.
Definition rank6_0_0 (i : nat) : nat := nth i [0;1;2;3] 0.
Theorem foil_6_0_0 : Example 3 2 4 raw6 keep6 0 (groups6_0 0) rank6_0_0.
Proof. exact (example_rule 3 2 4 raw6 keep6 0 (groups6_0 0) (conj report_6 (@conj (ltN 0 4) (eqB (keep6 0) lit) ltac:(unfold ltN;lia) eq_refl)) (proj1 (proj1 row_6_0 0 ltac:(lia))) rank6_0_0 eq_refl). Qed.
Definition test6_0_0_1 (i : nat) : bool := nth i [false;true;true] false.
Theorem item_6_0_0_1 : PrivateTest 3 2 4 raw6 keep6 0 (groups6_0 0) 1 test6_0_0_1.
Proof. exact (exhibit 3 2 4 raw6 keep6 0 (groups6_0 0) 1 test6_0_0_1 ltac:(lia) eq_refl eq_refl). Qed.
Definition test6_0_0_2 (i : nat) : bool := nth i [true;false;true] false.
Theorem item_6_0_0_2 : PrivateTest 3 2 4 raw6 keep6 0 (groups6_0 0) 2 test6_0_0_2.
Proof. exact (exhibit 3 2 4 raw6 keep6 0 (groups6_0 0) 2 test6_0_0_2 ltac:(lia) eq_refl eq_refl). Qed.
Definition test6_0_0_3 (i : nat) : bool := nth i [true;true;false] false.
Theorem item_6_0_0_3 : PrivateTest 3 2 4 raw6 keep6 0 (groups6_0 0) 3 test6_0_0_3.
Proof. exact (exhibit 3 2 4 raw6 keep6 0 (groups6_0 0) 3 test6_0_0_3 ltac:(lia) eq_refl eq_refl). Qed.
Theorem width_6 : forall p,ExactWidth 3 2 4 raw6 keep6 p <-> 3<=p.
Proof. apply (minimum 3 2 4 raw6 keep6 report_6 3).
  - intros i hi on s core.
    destruct i as [|i];[destruct (proj2 row_6_0 s core) as [q [a [e l]]];exact l|].
    destruct i as [|i];[discriminate|].
    destruct i as [|i];[discriminate|].
    destruct i as [|i];[discriminate|].
    lia.
  - right. exists 0,(groups6_0 0). split;[lia|]. split;[reflexivity|].
    split;[exact (proj1 (proj1 row_6_0 0 ltac:(lia)))|reflexivity].
Qed.

Definition raw7 (i x : nat) : bool := nth x (nth i [[false;false;false];[false;true;true];[true;false;true];[true;true;false]] []) false.
Definition keep7 (i : nat) : bool := nth i [true;false;false;false] false.
Theorem report_7 : FinalOnly 3 1 4 raw7 keep7.
Proof. exact (reachable 3 1 4 raw7 keep7 eq_refl). Qed.
Definition groups7_0 (i x : nat) : bool := nth x (nth i [[false;true;true;true]] []) false.
Theorem row_7_0 : Row 3 1 4 raw7 keep7 3 0 1 groups7_0.
Proof. exact (check_row 3 1 4 raw7 keep7 report_7 3 0 1 groups7_0 ltac:(lia) eq_refl eq_refl). Qed.
Definition rank7_0_0 (i : nat) : nat := nth i [0;1;2;3] 0.
Theorem foil_7_0_0 : Example 3 1 4 raw7 keep7 0 (groups7_0 0) rank7_0_0.
Proof. exact (example_rule 3 1 4 raw7 keep7 0 (groups7_0 0) (conj report_7 (@conj (ltN 0 4) (eqB (keep7 0) lit) ltac:(unfold ltN;lia) eq_refl)) (proj1 (proj1 row_7_0 0 ltac:(lia))) rank7_0_0 eq_refl). Qed.
Definition test7_0_0_1 (i : nat) : bool := nth i [true;false;false] false.
Theorem item_7_0_0_1 : PrivateTest 3 1 4 raw7 keep7 0 (groups7_0 0) 1 test7_0_0_1.
Proof. exact (exhibit 3 1 4 raw7 keep7 0 (groups7_0 0) 1 test7_0_0_1 ltac:(lia) eq_refl eq_refl). Qed.
Definition test7_0_0_2 (i : nat) : bool := nth i [false;true;false] false.
Theorem item_7_0_0_2 : PrivateTest 3 1 4 raw7 keep7 0 (groups7_0 0) 2 test7_0_0_2.
Proof. exact (exhibit 3 1 4 raw7 keep7 0 (groups7_0 0) 2 test7_0_0_2 ltac:(lia) eq_refl eq_refl). Qed.
Definition test7_0_0_3 (i : nat) : bool := nth i [false;false;true] false.
Theorem item_7_0_0_3 : PrivateTest 3 1 4 raw7 keep7 0 (groups7_0 0) 3 test7_0_0_3.
Proof. exact (exhibit 3 1 4 raw7 keep7 0 (groups7_0 0) 3 test7_0_0_3 ltac:(lia) eq_refl eq_refl). Qed.
Theorem width_7 : forall p,ExactWidth 3 1 4 raw7 keep7 p <-> 3<=p.
Proof. apply (minimum 3 1 4 raw7 keep7 report_7 3).
  - intros i hi on s core.
    destruct i as [|i];[destruct (proj2 row_7_0 s core) as [q [a [e l]]];exact l|].
    destruct i as [|i];[discriminate|].
    destruct i as [|i];[discriminate|].
    destruct i as [|i];[discriminate|].
    lia.
  - right. exists 0,(groups7_0 0). split;[lia|]. split;[reflexivity|].
    split;[exact (proj1 (proj1 row_7_0 0 ltac:(lia)))|reflexivity].
Qed.

Definition raw8 (i x : nat) : bool := nth x (nth i [[];[];[]] []) false.
Definition keep8 (i : nat) : bool := nth i [true;false;false] false.
Theorem report_8 : FinalOnly 0 1 3 raw8 keep8.
Proof. exact (reachable 0 1 3 raw8 keep8 eq_refl). Qed.
Definition groups8_0 (i x : nat) : bool := nth x (nth i [[false;true;false];[false;false;true]] []) false.
Theorem row_8_0 : Row 0 1 3 raw8 keep8 1 0 2 groups8_0.
Proof. exact (check_row 0 1 3 raw8 keep8 report_8 1 0 2 groups8_0 ltac:(lia) eq_refl eq_refl). Qed.
Definition rank8_0_0 (i : nat) : nat := nth i [1;2;0] 0.
Theorem foil_8_0_0 : Example 0 1 3 raw8 keep8 0 (groups8_0 0) rank8_0_0.
Proof. exact (example_rule 0 1 3 raw8 keep8 0 (groups8_0 0) (conj report_8 (@conj (ltN 0 3) (eqB (keep8 0) lit) ltac:(unfold ltN;lia) eq_refl)) (proj1 (proj1 row_8_0 0 ltac:(lia))) rank8_0_0 eq_refl). Qed.
Definition test8_0_0_1 (i : nat) : bool := nth i [] false.
Theorem item_8_0_0_1 : PrivateTest 0 1 3 raw8 keep8 0 (groups8_0 0) 1 test8_0_0_1.
Proof. exact (exhibit 0 1 3 raw8 keep8 0 (groups8_0 0) 1 test8_0_0_1 ltac:(lia) eq_refl eq_refl). Qed.
Definition rank8_0_1 (i : nat) : nat := nth i [1;0;2] 0.
Theorem foil_8_0_1 : Example 0 1 3 raw8 keep8 0 (groups8_0 1) rank8_0_1.
Proof. exact (example_rule 0 1 3 raw8 keep8 0 (groups8_0 1) (conj report_8 (@conj (ltN 0 3) (eqB (keep8 0) lit) ltac:(unfold ltN;lia) eq_refl)) (proj1 (proj1 row_8_0 1 ltac:(lia))) rank8_0_1 eq_refl). Qed.
Definition test8_0_1_2 (i : nat) : bool := nth i [] false.
Theorem item_8_0_1_2 : PrivateTest 0 1 3 raw8 keep8 0 (groups8_0 1) 2 test8_0_1_2.
Proof. exact (exhibit 0 1 3 raw8 keep8 0 (groups8_0 1) 2 test8_0_1_2 ltac:(lia) eq_refl eq_refl). Qed.
Theorem width_8 : forall p,ExactWidth 0 1 3 raw8 keep8 p <-> 1<=p.
Proof. apply (minimum 0 1 3 raw8 keep8 report_8 1).
  - intros i hi on s core.
    destruct i as [|i];[destruct (proj2 row_8_0 s core) as [q [a [e l]]];exact l|].
    destruct i as [|i];[discriminate|].
    destruct i as [|i];[discriminate|].
    lia.
  - right. exists 0,(groups8_0 1). split;[lia|]. split;[reflexivity|].
    split;[exact (proj1 (proj1 row_8_0 1 ltac:(lia)))|reflexivity].
Qed.

Definition raw9 (i x : nat) : bool := nth x (nth i [[];[]] []) false.
Definition keep9 (i : nat) : bool := nth i [true;true] false.
Theorem report_9 : ~FinalOnly 0 0 2 raw9 keep9.
Proof. exact (no_sole 0 0 2 raw9 keep9 0 ltac:(lia) eq_refl eq_refl). Qed.

Definition raw10 (i x : nat) : bool := nth x (nth i [[]] []) false.
Definition keep10 (i : nat) : bool := nth i [false] false.
Definition absent10 (i : nat) : bool := nth i [] false.
Theorem report_10 : ~FinalOnly 0 0 1 raw10 keep10.
Proof. exact (lost 0 0 1 raw10 keep10 absent10 0 ltac:(lia) ltac:(apply Nat.leb_le;reflexivity) eq_refl eq_refl). Qed.

Definition raw11 (i x : nat) : bool := nth x (nth i [] []) false.
Definition keep11 (i : nat) : bool := nth i [] false.
Theorem report_11 : FinalOnly 0 0 0 raw11 keep11.
Proof. exact (reachable 0 0 0 raw11 keep11 eq_refl). Qed.
Theorem width_11 : forall p,ExactWidth 0 0 0 raw11 keep11 p <-> 0<=p.
Proof. apply (minimum 0 0 0 raw11 keep11 report_11 0).
  - intros i hi on s core.
    lia.
  - left. reflexivity.
Qed.

Definition raw12 (i x : nat) : bool := nth x (nth i [[false;false];[false;false];[false;true];[true;false]] []) false.
Definition keep12 (i : nat) : bool := nth i [true;false;false;false] false.
Theorem report_12 : FinalOnly 2 1 4 raw12 keep12.
Proof. exact (reachable 2 1 4 raw12 keep12 eq_refl). Qed.
Definition groups12_0 (i x : nat) : bool := nth x (nth i [[false;true;false;false];[false;false;true;true]] []) false.
Theorem row_12_0 : Row 2 1 4 raw12 keep12 2 0 2 groups12_0.
Proof. exact (check_row 2 1 4 raw12 keep12 report_12 2 0 2 groups12_0 ltac:(lia) eq_refl eq_refl). Qed.
Definition rank12_0_0 (i : nat) : nat := nth i [2;3;0;1] 0.
Theorem foil_12_0_0 : Example 2 1 4 raw12 keep12 0 (groups12_0 0) rank12_0_0.
Proof. exact (example_rule 2 1 4 raw12 keep12 0 (groups12_0 0) (conj report_12 (@conj (ltN 0 4) (eqB (keep12 0) lit) ltac:(unfold ltN;lia) eq_refl)) (proj1 (proj1 row_12_0 0 ltac:(lia))) rank12_0_0 eq_refl). Qed.
Definition test12_0_0_1 (i : nat) : bool := nth i [false;false] false.
Theorem item_12_0_0_1 : PrivateTest 2 1 4 raw12 keep12 0 (groups12_0 0) 1 test12_0_0_1.
Proof. exact (exhibit 2 1 4 raw12 keep12 0 (groups12_0 0) 1 test12_0_0_1 ltac:(lia) eq_refl eq_refl). Qed.
Definition rank12_0_1 (i : nat) : nat := nth i [1;0;2;3] 0.
Theorem foil_12_0_1 : Example 2 1 4 raw12 keep12 0 (groups12_0 1) rank12_0_1.
Proof. exact (example_rule 2 1 4 raw12 keep12 0 (groups12_0 1) (conj report_12 (@conj (ltN 0 4) (eqB (keep12 0) lit) ltac:(unfold ltN;lia) eq_refl)) (proj1 (proj1 row_12_0 1 ltac:(lia))) rank12_0_1 eq_refl). Qed.
Definition test12_0_1_2 (i : nat) : bool := nth i [true;false] false.
Theorem item_12_0_1_2 : PrivateTest 2 1 4 raw12 keep12 0 (groups12_0 1) 2 test12_0_1_2.
Proof. exact (exhibit 2 1 4 raw12 keep12 0 (groups12_0 1) 2 test12_0_1_2 ltac:(lia) eq_refl eq_refl). Qed.
Definition test12_0_1_3 (i : nat) : bool := nth i [false;true] false.
Theorem item_12_0_1_3 : PrivateTest 2 1 4 raw12 keep12 0 (groups12_0 1) 3 test12_0_1_3.
Proof. exact (exhibit 2 1 4 raw12 keep12 0 (groups12_0 1) 3 test12_0_1_3 ltac:(lia) eq_refl eq_refl). Qed.
Theorem width_12 : forall p,ExactWidth 2 1 4 raw12 keep12 p <-> 2<=p.
Proof. apply (minimum 2 1 4 raw12 keep12 report_12 2).
  - intros i hi on s core.
    destruct i as [|i];[destruct (proj2 row_12_0 s core) as [q [a [e l]]];exact l|].
    destruct i as [|i];[discriminate|].
    destruct i as [|i];[discriminate|].
    destruct i as [|i];[discriminate|].
    lia.
  - right. exists 0,(groups12_0 1). split;[lia|]. split;[reflexivity|].
    split;[exact (proj1 (proj1 row_12_0 1 ltac:(lia)))|reflexivity].
Qed.
