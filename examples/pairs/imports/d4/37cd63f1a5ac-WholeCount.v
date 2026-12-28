(* A fork is a disjoint split by the next low digit. *)
From Stdlib Require Import ZArith Arith Lia List.
Require Import PolynomialRows SplitRows ScaledRows WordScale MixedTail BranchModel
               WordLifts ExactLists OneRegion FourSites.
Open Scope bool_scope.
Open Scope Z_scope.

Lemma halves z d :
  z mod bits (S d)=z mod bits d \/ z mod bits (S d)=z mod bits d+bits d.
Proof.
  pose proof (word_bounds (S d) z) as U. rewrite (twice d) in U at 3.
  pose proof (word_bounds d z) as V.
  pose proof (Z.div_mod (z mod bits (S d)) (bits d) (nonzero d)) as U0. rewrite view_more in U0 by lia. set (u:=(z mod bits (S d))/bits d) in *.
  assert (u=0 \/ u=1) by (pose proof (positive d);nia).
  destruct H as [->| ->];lia.
Qed.

Theorem tree_count k q a d t : checkTree (Z.of_nat k) a d t=true -> 0<=a<bits d -> (55<=q)%nat ->
     counts (portion k a d q) (total (Z.of_nat k) a d t).
Proof.
  revert a d;induction t as [l|p I r J];intros a d M A L;cbn [checkTree total] in *.
  - destruct (passes _ _ _ _ M) as [_ [[_ E] _]];apply beyond;[exact M|lia].
  - apply Bool.andb_true_iff in M as [X Y].
    assert (N:forall z,portion k a (S d) q z -> portion k (a+bits d) (S d) q z -> False).
    { intros z [_ U] [_ V];pose proof (positive d);lia. }
    eapply recount;[exact (both_lists _ _ _ _ (I _ _ X ltac:(rewrite twice;lia) L) (J _ _ Y ltac:(rewrite twice;lia) L) N)| |reflexivity].
    intro z;unfold portion. split.
    + pose proof (word_bounds d z).
      destruct (halves z d);intros [[U V]|[U V]];split;try assumption;lia.
    + intros [G H]. destruct (halves z d);[left|right];split;[exact G|lia|exact G|lia].
Qed.

Lemma low0 z : z mod bits O=0.
Proof. apply Z.mod_1_r. Qed.

Lemma nat_seen k q z : seen k q (Z.of_nat z) <-> reaches k q z.
Proof. rewrite seen_iff,Nat2Z.id;split;[tauto|intro;split;[lia|assumption]]. Qed.

Definition precise k q n := exists xs:list nat,NoDup xs /\
   (forall z,reaches k q z <-> In z xs) /\ Z.of_nat (length xs)=n.
Lemma full_count k q t : checkTree (Z.of_nat k) 0 0 t=true -> (55<=q)%nat ->
   precise k q (total (Z.of_nat k) 0 0 t).
Proof.
  intros T Q. destruct (tree_count k q 0 O t T ltac:(change (0<=0<1);lia) Q)
      as [xs [U [N R]]].
  assert (L:map Z.of_nat (map Z.to_nat xs)=xs).
  { rewrite map_map. change (map (fun z=>Z.of_nat (Z.to_nat z)) xs=xs).
    transitivity (map (fun z:Z=>z) xs);[|apply map_id]. apply map_ext_in;intros z I.
    apply Z2Nat.id. apply R in I. exact (proj1 (seen_range _ _ _ (proj1 I))). }
  exists (map Z.to_nat xs);split.
  - apply (NoDup_map_inv Z.of_nat);now rewrite L.
  - split;[|now rewrite length_map]. intro z;rewrite <-nat_seen,in_map_iff;split.
    + intro E;exists (Z.of_nat z);split;[now rewrite Nat2Z.id|apply R;split;[assumption|apply low0]].
    + intros [u [<- Y]]. apply R in Y. rewrite Z2Nat.id by exact (proj1 (seen_range _ _ _ (proj1 Y))).
      exact (proj1 Y).
Qed.

Fixpoint pick t d z :=
  match t with
  | finish l=>l
  | fork p q=>if z mod bits (S d)=?z mod bits d then pick p (S d) z else pick q (S d) z
  end.

Lemma path k a d t z : checkTree (Z.of_nat k) a d t=true -> z mod bits d=a ->
   exists e,pass (Z.of_nat k) (z mod bits e) e (pick t d z)=true.
Proof.
  revert a d. induction t as [l|p I r J];intros a d T E;cbn [checkTree pick] in *.
  - exists d;now rewrite E.
  - apply Bool.andb_true_iff in T as [X Y]. destruct (Z.eqb_spec (z mod bits (S d)) (z mod bits d)).
    + eapply I;[exact X|lia].
    + eapply J;[exact Y|destruct (halves z d);lia].
Qed.

Lemma query k t y H :
   checkTree (Z.of_nat k) 0 0 t=true -> width (pick t 0 y)=H ->
   0<=y<bits H -> selected (pick t 0 y) y k=true -> seen k H y.
Proof.
  intros T <- R V.
  destruct (path _ _ _ _ y T (low0 _)) as [d G].
  destruct (passes _ _ _ _ G) as [_ [_ [_ [_ [_ [_ S0]]]]]].
  destruct (S0 y eq_refl R) as [r F].
  exact (proj2 (which_word _ _ _ _ _ R F) V).
Qed.

Lemma split_all k t m z w :
   checkTree (Z.of_nat k) 0 0 t=true -> seen k m z -> seen k m w ->
   z mod bits 55=w mod bits 55 -> z=w.
Proof.
  intros T Z0 W E.
  destruct (Nat.lt_ge_cases m 55) as [A|A].
  - apply (f_equal (fun r=>r mod bits m)) in E. cbn beta in E.
    rewrite !view_more in E by lia.
    rewrite (Z.mod_small _ _ (seen_range _ _ _ Z0)),(Z.mod_small _ _ (seen_range _ _ _ W)) in E;assumption.
  - destruct (path _ _ _ _ z T (low0 _)) as [d G].
    destruct (passes _ _ _ _ G) as [_ [[D L] [_ [_ [_ [_ S0]]]]]].
    set (H:=width _) in *. set (y:=z mod bits H).
    assert (P:y mod bits d=z mod bits d) by (unfold y;apply view_more,D).
    destruct (S0 y P (word_bounds _ _)) as [r F].
    pose proof (down k m z H Z0 ltac:(lia)) as U.
    rewrite (proj1 (which_word _ _ _ _ _ (word_bounds _ _) F) U) in F.
    destruct (one_word k H y r m ltac:(lia) (word_bounds _ _) F) as [s [_ [_ J]]].
    transitivity s;[apply J;easy|symmetry;apply J;[exact W|]].
    rewrite <- (view_more 55 H w L),<-E,view_more by lia;reflexivity.
Qed.
