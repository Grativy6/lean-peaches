(* A shared 54-bit ending needs a moving old word at depth 55.
   Test this necessary condition on all leaves before enumerating any pairs. *)
From Stdlib Require Import List ZArith Arith Lia.
Require Import PolynomialRows SplitRows ScaledRows WordScale WordLifts
        RawPrefix MixedTail BranchModel WholeCount.
Open Scope bool_scope.
Open Scope Z_scope.

Definition possible (candidates:list Z) l :=
   if (width l=?55)%nat && moving l then
      existsb (Z.eqb (saved l-bits 54)) candidates
   else true.
Fixpoint survey candidates t :=
  match t with
  | finish l=>possible candidates l
  | fork p q=>survey candidates p && survey candidates q
  end.
Lemma consult candidates t d z : survey candidates t=true ->
   possible candidates (pick t d z)=true.
Proof.
  revert d;induction t as [l|p I r J];intros d H;cbn [survey pick] in *;[exact H|].
  apply Bool.andb_true_iff in H as [P Q];destruct (Z.eqb _ _);auto.
Qed.

Lemma shallow k x y r b d :
   (d<=54)%nat -> seen k 55 x -> seen k 55 y ->
   x mod bits 54=y mod bits 54 ->
   slope r b (disk (prefix k k) (y mod bits d) d) -> x=y.
Proof.
  intros Q X Y R F. pose proof (word_bounds d y) as B.
  pose proof (down k 55 y d Y ltac:(lia)) as D.
  rewrite (proj1 (which_word _ _ _ _ _ B F) D) in F.
  destruct (one_word k d _ _ 55 ltac:(lia) B F) as [z [_ [_ U]]].
  transitivity z;[apply U;[assumption|]|symmetry;apply U;auto].
  rewrite <- (view_more 54 d x Q),R,view_more by lia;reflexivity.
Qed.

Theorem twin_only k t candidates x :
   checkTree (Z.of_nat k) 0 0 t=true -> survey candidates t=true ->
   Z.of_nat k<bits 54 -> seen k 55 x -> seen k 55 (x+bits 54) -> In x candidates.
Proof.
  intros G V K X Y. pose proof (seen_range _ _ _ X) as B.
  set (y:=x+bits 54) in *.
  destruct (path _ _ _ _ y G (low0 _)) as [d R].
  pose proof (consult candidates t 0 y V) as L. set (l:=pick t 0 y) in *.
  destruct (passes _ _ _ _ R) as [_ [[D H] [_ [_ [_ [_ F]]]]]].
  destruct (F (y mod bits (width l)) (view_more _ d y D) (word_bounds _ _)) as [r U].
  assert (J:width l=55%nat).
  { destruct (Nat.eq_dec (width l) 55);[assumption|].
    assert (E:x mod bits 54=y mod bits 54).
    { apply mod_equal. exists (-1);unfold y;ring. }
    pose proof (shallow k x y r _ (width l) ltac:(lia) X Y E U).
    pose proof (positive 54);unfold y in *;lia. }
  rewrite J in U. rewrite (Z.mod_small _ _ (seen_range _ _ _ Y)) in U.
  pose proof (proj1 (which_word _ _ _ _ _ (seen_range _ _ _ Y) U) Y) as W.
  unfold selected,later in W.
  rewrite Bool.orb_true_iff,!Bool.andb_true_iff,Z.eqb_eq,Z.ltb_lt,Z.leb_le in W.
  destruct W as [[M E]|W];[|unfold y in W;lia].
  unfold possible in L;rewrite J,M in L.
  change (existsb (Z.eqb (saved l-bits 54)) candidates=true) in L.
  apply existsb_exists in L. destruct L as [u [I E0]];apply Z.eqb_eq in E0.
  replace x with u by (unfold y in E;lia);assumption.
Qed.

Definition checkSeen n t y :=
   let l:=pick t 0 y in
   (width l=?55)%nat && (0<=?y) && (y<?bits 55) &&
    ((moving l && (y=?saved l)) || ((Z.of_nat (cutoff l) <? y) && (y<=?n))).
Lemma check_ok k t y : checkTree (Z.of_nat k) 0 0 t=true ->
    checkSeen (Z.of_nat k) t y=true -> seen k 55 y.
Proof.
  unfold checkSeen. rewrite !Bool.andb_true_iff,Nat.eqb_eq,Z.leb_le,Z.ltb_lt.
  intros G [[[U P] B] J];apply (query k t _ _ G U);auto.
Qed.

Definition twins n t xs :=
  forallb (fun x=>checkSeen n t x && checkSeen n t (x+bits 54)) xs.
Theorem twin_iff k t candidates x :
   checkTree (Z.of_nat k) 0 0 t=true -> survey candidates t=true ->
   Z.of_nat k<bits 54 -> twins (Z.of_nat k) t candidates=true ->
   (seen k 55 x /\ seen k 55 (x+bits 54) <-> In x candidates).
Proof.
  intros G V K J;split.
  - intros [X Y];exact (twin_only _ _ _ _ G V K X Y).
  - unfold twins in J. rewrite forallb_forall in J.
    intro P;specialize (J x P). apply Bool.andb_true_iff in J.
    split;apply (check_ok _ _ _ G);tauto.
Qed.
