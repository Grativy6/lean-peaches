From Stdlib Require Import NArith List Bool Lia PeanoNat.
Require Import Layouts FieldTest FiftyTwo ThreeMarks PrivateLabels NineLabels Sunflower.
Import ListNotations.
Open Scope N_scope.



(* Test all one-observer deletions. The proper_law theorem covers arbitrary smaller groups. *)
Definition Valid (xs:list N) := NoDup xs /\ forall x,In x xs -> In x designs.
Definition Essential (xs:list N) :=
  Wins (pool xs) /\ forall ys,In ys (drops xs) -> ~Wins (pool ys).

Definition InBudget (n labels:nat) :=
  exists xs, Valid xs /\ Essential xs /\ length xs=n /\ (weight (pool xs)<=labels)%nat.

Theorem bounded_law (xs:list N) (v:Valid xs) : Bounded xs.
Proof. intros x h. exact (proj1 (proj1 (sample_law x) (proj2 v x h))). Qed.

Theorem pooled_law (xs:list N) (v:Valid xs) : pool xs < 2048.
Proof. exact (PrivateLabels.bounded_law xs (EveryVoice.bounded_law xs v)). Qed.

Theorem witness_law (m:N) (h:m<2048) :
    Wins m <-> exists w,In w winners /\ Layouts.subset w m=true.
Proof. rewrite (proj1 (entire_law m h)). unfold containsWinner. apply existsb_exists. Qed.

Theorem essential_law (xs:list N) (v:Valid xs) :
    Essential xs <-> Wins (pool xs) /\
      forall w,In w winners -> Layouts.subset w (pool xs)=true -> Matters w xs.
Proof.
  split.
  - intro h. split. exact (proj1 h).
    intros w hw s ys del eq. apply (proj2 h ys del).
    assert (inside:Layouts.subset w (pool ys)=true).
    { unfold Layouts.subset. apply N.eqb_eq. rewrite N.land_comm.
      exact (eq_trans eq (full_law w xs s)). }
    exact (more_law _ _ inside (Winners.winners_law _ hw)).
  - intros [ok test]. split. exact ok. intros ys del won.
    pose proof (sub_law xs ys del) as inc.
    pose proof (PrivateLabels.bounded_law ys (fun x i=>EveryVoice.bounded_law xs v x (inc x i))) as small.
    destruct (proj1 (witness_law _ small) won) as [w [mem h]].
    pose proof (trans_law _ _ _ h (monotone_law _ _ inc)) as total.
    exact (test w mem total ys del (eq_trans (full_law _ _ h) (eq_sym (full_law _ _ total)))).
Qed.

Theorem proper_law (xs ys:list N) (v:Valid xs) (h:Essential xs)
    (inc:forall u,In u ys->In u xs) (proper:exists u,In u xs /\ ~In u ys) :
    Defeat (pool ys) /\ ~Wins (pool ys).
Proof.
  destruct proper as [u [i j]]. destruct (drop_law xs u i) as [zs [m k]].
  assert (less:subset (pool ys) (pool zs)=true).
  { apply monotone_law. intros a ha. apply k. exact (inc a ha). intros e. subst a. contradiction. }
  assert (lose:~Wins (pool ys)) by (intro g;exact (proj2 h zs m (more_law _ _ less g))).
  pose proof (PrivateLabels.bounded_law ys
    (fun x f=>EveryVoice.bounded_law xs v x (inc x f))) as small.
  exact (conj (proj1 (proj2 (proj2 (entire_law _ small))) lose) lose).
Qed.

Theorem nonempty_law (xs:list N) (h:Essential xs) : xs<>[].
Proof.
  intros e. subst xs.
  pose proof (proj1 (proj1 (entire_law 0 (ltac:(lia)))) (proj1 h)) as j.
  vm_compute in j. discriminate.
Qed.

Theorem upper_law (xs:list N) (v:Valid xs) (h:Essential xs) : (length xs<=5)%nat.
Proof.
  destruct (proj1 (witness_law _ (pooled_law _ v)) (proj1 h)) as [w [mem f]].
  pose proof (proj2 (proj1 (essential_law xs v) h) w mem f) as g.
  pose proof (proj1 (forallb_forall _ _) (proj1 (proj2 (proj2 table_law))) w mem) as flags.
  apply andb_true_iff in flags. destruct flags as [small size].
  apply N.ltb_lt in small. unfold five in size. apply Nat.eqb_eq in size.
  pose proof (PrivateLabels.count_law w xs small g) as p.
  rewrite (full_law _ _ f),size in p. exact p.
Qed.

Theorem lower_law (xs:list N) (v:Valid xs) (h:Essential xs) :
    (length xs+4<=weight (pool xs))%nat.
Proof.
  assert (m:Matters (pool xs) xs).
  { intros ys del eq.
    assert (s:Layouts.subset (pool xs) (pool ys)=true).
    { unfold Layouts.subset. apply N.eqb_eq. unfold view in eq.
      rewrite N.land_comm,eq,N.land_diag. reflexivity. }
    exact (proj2 h ys del (more_law _ _ s (proj1 h))). }
  assert (wid:forall x,In x xs->(5<=weight (N.land x (pool xs)))%nat).
  { intros x i. rewrite (row_view_law x xs i),(proj2 (proj1 (sample_law x) (proj2 v x i))). lia. }
  pose proof (price_law (pool xs) 5 xs (pooled_law _ v) m (nonempty_law _ h) wid) as z.
  unfold view in z. rewrite N.land_diag in z. lia.
Qed.

Theorem key_law (m:N) (h:m<2048) (zone:Layouts.subset m 511=true) :
    Wins m <-> Layouts.subset key m=true.
Proof.
  split.
  - intro won. destruct (proj1 (witness_law m h) won) as [w [h1 h2]].
    assert (f:In w (filter (fun w=>Layouts.subset w 511) winners)).
    { apply filter_In. exact (conj h1 (trans_law _ _ _ h2 zone)). }
    rewrite window_law in f. destruct f as [e|x]. rewrite e. exact h2. contradiction.
  - intro s. exact (more_law _ _ s Winners.win19_law).
Qed.

Theorem construction_law (n:nat) (l:(1<=n)%nat) (u:(n<=5)%nat) :
    Valid (family n) /\ Essential (family n) /\ length (family n)=n /\ weight (pool (family n))=(n+4)%nat.
Proof.
  destruct (unpack_law _ _ (each_law n l u)) as [a [b [c [d [e [f g]]]]]].
  assert (v:Valid (family n)) by (split;assumption).
  split. exact v. split;[|exact (conj b d)].
  split. exact (proj2 (key_law _ (pooled_law _ v) e) f).
  intros ys m won. pose proof (sub_law _ _ m) as inc.
  pose proof (PrivateLabels.bounded_law ys
    (fun x h=>EveryVoice.bounded_law _ v x (inc x h))) as small.
  pose proof (trans_law _ _ _ (monotone_law _ _ inc) e) as sub.
  pose proof (proj1 (key_law _ small sub) won) as yes.
  rewrite (g _ m) in yes. discriminate.
Qed.

Theorem four_law :
    Valid quartet /\ Essential quartet /\ length quartet=4%nat /\ weight (pool quartet)=8%nat /\
    (forall ys,In ys (drops quartet) -> Defeat (pool ys)).
Proof.
  destruct (construction_law 4 (ltac:(lia)) (ltac:(lia))) as [v [h [l k]]].
  refine (conj v (conj h (conj l (conj k _)))).
  intros ys mem.
  pose proof (PrivateLabels.bounded_law ys
    (fun x i=>EveryVoice.bounded_law quartet v x (sub_law _ _ mem x i))) as small.
  exact (proj1 (proj2 (proj2 (entire_law _ small))) (proj2 h ys mem)).
Qed.

Theorem spectrum_law (n labels:nat) :
    InBudget n labels <-> (1<=n /\ n<=5 /\ n+4<=labels)%nat.
Proof.
  split.
  - intros [xs [v [h [eq size]]]]. subst n.
    pose proof (nonempty_law xs h) as k. pose proof (upper_law xs v h) as e.
    pose proof (lower_law xs v h) as z.
    destruct xs;[contradiction|cbn [length] in *;lia].
  - intros [l [u z]]. destruct (construction_law n l u) as [v [h [size eq]]].
    exists (family n). rewrite eq. exact (conj v (conj h (conj size z))).
Qed.

Theorem equality_law (xs:list N) (v:Valid xs) (h:Essential xs) (two:(2<=length xs)%nat) :
    weight (pool xs)=(length xs+4)%nat <-> Sunflower.Flower xs 4.
Proof.
  pose proof (EveryVoice.bounded_law xs v) as b.
  assert (sizes:forall x,In x xs -> weight x=5%nat) by (intros x hx;exact (proj2 (proj1 (sample_law x) (proj2 v x hx)))).
  split.
  - intro c.
    assert (m:Matters (pool xs) xs).
    { intros ys del eq. apply (proj2 h ys del). refine (more_law _ _ _ (proj1 h)).
      unfold Layouts.subset. apply N.eqb_eq. unfold view in eq. rewrite N.land_comm,eq,N.land_diag. reflexivity. }
    exact (Sunflower.flower_law xs 4 b m two sizes c).
  - intros [core [w [inside _]]].
    exact (Nat.le_antisymm _ _ (Sunflower.common_law xs 4 b sizes core w inside) (lower_law xs v h)).
Qed.

Theorem example_law :
    Valid quartet /\ Essential quartet /\ Sunflower.Flower quartet 4 /\
    (forall ys,(forall t,In t ys -> In t quartet) -> (exists t, In t quartet /\ ~In t ys) ->
        Defeat (pool ys) /\ ~Wins (pool ys)).
Proof.
  destruct four_law as [v [h [l [k f]]]].
  refine (conj v (conj h (conj _ (fun ys=>proper_law quartet ys v h)))).
  apply (proj1 (equality_law quartet v h (ltac:(lia)))). rewrite l. exact k.
Qed.

Definition LosingGroup (n budget:nat) :=
  exists xs,Valid xs /\ Essential xs /\ length xs=n /\ (weight (pool xs)<=budget)%nat /\
    forall x,In x xs -> Defeat x /\ ~Wins x.

Theorem losing_law (n budget:nat) :
    LosingGroup n budget <-> (2<=n /\ n<=5 /\ n+4<=budget)%nat.
Proof.
  split.
  - intros [xs [v [h [z [w alone]]]]].
    pose proof (proj1 (spectrum_law n budget) (ex_intro _ xs (conj v (conj h (conj z w))))) as u.
    destruct xs as [|a [|b tail]];cbn [length] in z;try lia.
    pose proof (proj1 h) as won. cbn [pool] in won. rewrite N.lor_0_r in won.
    exfalso. exact (proj2 (alone a (or_introl eq_refl)) won).
  - intros [l [u w]]. destruct (construction_law n (ltac:(lia)) u) as [v [h [len sz]]].
    exists (family n). refine (conj v (conj h (conj len (conj _ _)))). lia.
    intros x mem.
    assert (proper:exists a,In a (family n) /\ ~In a [x]).
    { destruct (family n) as [|p [|q rest]];cbn [length] in len;try lia.
      destruct (N.eq_dec p x) as [eq|diff].
      - subst p. exists q. split. right;left;reflexivity.
        intros [e|e];[|contradiction]. subst q. destruct v as [ok _]. inversion ok as [|? ? miss _];subst. apply miss. left. reflexivity.
      - exists p. split. left. reflexivity. intros [e|e];[congruence|contradiction]. }
    assert (inc:forall a,In a [x] -> In a (family n)).
    { intros a [e|e]. subst a. exact mem. contradiction. }
    pose proof (proper_law _ [x] v h inc proper) as bad.
    cbn [pool] in bad. rewrite N.lor_0_r in bad. exact bad.
Qed.
