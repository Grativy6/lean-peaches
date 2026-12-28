(* Generalize #120's tally to a per-tree width bound. All terminal
   checks in a tree share a single row of proven interpolation weights. *)
From Stdlib Require Import ZArith Arith Lia List Bool.
Require Import PolynomialRows SplitRows ScaledRows WordScale MixedTail WordLifts
               SmallWeights BranchModel ExactLists OneRegion WholeCount NewLeaf.
Open Scope bool_scope.
Open Scope Z_scope.

Fixpoint checked b n R ws height a d t :=
  match t with
  | finish l=>approve b n R ws height a d l
  | fork p q=>checked b n R ws height a (S d) p && checked b n R ws height (a+bits d) (S d) q
  end.
Section Disk.
Variable k n prec:nat.
Variable ws:list Z.
Variable ceiling:nat.
Hypothesis costs : SmallWeights.aligned k prec n ws.

Theorem seed_width a d l : approve (Z.of_nat k) n prec ws ceiling a d l=true ->
   counts (portion k a d (width l)) (BranchModel.bill (Z.of_nat k) a d l).
Proof.
  intro J;destruct (leads _ _ _ _ _ _ _ _ costs J) as [A [L [C [K [E [P S0]]]]]].
  pose proof (fresh_count _ _ _ _ A C E) as X.
  pose proof (maybe (moving l) (saved l)) as Y.
  assert (D:forall z,fresh k a d (cutoff l) z -> moving l=true /\ z=saved l -> False).
  { intros z [_ H] [T U]. specialize (P T);lia. }
  eapply recount;[exact (both_lists _ _ _ _ X Y D)| |reflexivity].
  intro z;split.
  - intro H.
    assert (B:0<=z<bits (width l) /\ z mod bits d=a /\ selected l z k=true).
    { unfold selected,later.
      rewrite Bool.orb_true_iff,!Bool.andb_true_iff,Z.eqb_eq,Z.ltb_lt,Z.leb_le.
      destruct H as [[M R]|[W ->]];[split;[lia|tauto]|specialize (P W);tauto]. }
    destruct B as [R [M T]];destruct (S0 z M R) as [r F].
    split;[apply (which_word _ _ _ _ _ R F)|];assumption.
  - intros [V M]. pose proof (seen_range _ _ _ V) as R.
    destruct (S0 z M R) as [r F]. apply (which_word _ _ _ _ _ R F) in V.
    unfold selected,later in V.
    rewrite Bool.orb_true_iff,!Bool.andb_true_iff,Z.eqb_eq,Z.ltb_lt,Z.leb_le in V.
    unfold fresh;tauto.
Qed.

Theorem hold a d l q : approve (Z.of_nat k) n prec ws ceiling a d l=true -> (width l<=q)%nat ->
   counts (portion k a d q) (BranchModel.bill (Z.of_nat k) a d l).
Proof.
  intros J L;destruct (leads _ _ _ _ _ _ _ _ costs J) as [_ [[D _] [_ [_ [_ [_ S0]]]]]].
  eapply relabel with (g:=fun z=>z mod bits (width l));[apply seed_width,J| |].
  - intros z [V M];split;[exact (down _ _ _ _ V L)|now rewrite view_more by lia].
  - intros y [V M]. pose proof (seen_range _ _ _ V) as R.
    destruct (S0 y M R) as [r F]. apply (which_word _ _ _ _ _ R F) in V.
    rewrite V in F. destruct (one_word _ _ _ _ q L R F) as [z [Z0 [E U]]].
    exists z;split.
    + split;[exact Z0|]. rewrite <-M,<-E,view_more by lia;reflexivity.
    + split;[exact E|]. intros w [W _];apply U,W.
Qed.

Theorem gather q a d t : checked (Z.of_nat k) n prec ws ceiling a d t=true -> 0<=a<bits d -> (ceiling<=q)%nat ->
     counts (portion k a d q) (total (Z.of_nat k) a d t).
Proof.
  revert a d;induction t as [l|p I r J];intros a d M A L;cbn [checked total] in *.
  - destruct (leads _ _ _ _ _ _ _ _ costs M) as [_ [[_ E] _]];apply hold;[exact M|lia].
  - apply Bool.andb_true_iff in M as [X Y].
    assert (N:forall z,portion k a (S d) q z -> portion k (a+bits d) (S d) q z -> False).
    { intros z [_ U] [_ V];pose proof (positive d);lia. }
    eapply recount;[exact (both_lists _ _ _ _ (I _ _ X ltac:(rewrite twice;lia) L) (J _ _ Y ltac:(rewrite twice;lia) L) N)| |reflexivity].
    intro z;unfold portion. split.
    + pose proof (word_bounds d z).
      destruct (halves z d);intros [[U V]|[U V]];split;try assumption;lia.
    + intros [G H]. destruct (halves z d);[left|right];split;[exact G|lia|exact G|lia].
Qed.

Lemma fixed_count q t : checked (Z.of_nat k) n prec ws ceiling 0 0 t=true -> (ceiling<=q)%nat ->
   precise k q (total (Z.of_nat k) 0 0 t).
Proof.
  intros T Q. destruct (gather q 0 O t T ltac:(change (0<=0<1);lia) Q)
      as [xs [U [N S0]]].
  assert (L:map Z.of_nat (map Z.to_nat xs)=xs).
  { rewrite map_map. change (map (fun z=>Z.of_nat (Z.to_nat z)) xs=xs).
    transitivity (map (fun z:Z=>z) xs);[|apply map_id]. apply map_ext_in;intros z I.
    apply Z2Nat.id. apply S0 in I. exact (proj1 (seen_range _ _ _ (proj1 I))). }
  exists (map Z.to_nat xs);split.
  - apply (NoDup_map_inv Z.of_nat);now rewrite L.
  - split;[|now rewrite length_map]. intro z;rewrite <-nat_seen,in_map_iff;split.
    + intro E;exists (Z.of_nat z);split;[now rewrite Nat2Z.id|apply S0;split;[assumption|apply low0]].
    + intros [u [<- Y]]. apply S0 in Y. rewrite Z2Nat.id by exact (proj1 (seen_range _ _ _ (proj1 Y))).
      exact (proj1 Y).
Qed.


End Disk.

Record plan := bundle { last:nat; precision:nat; bound:nat; cover:tree }.
Definition confirms b missing plan :=
 let '(bundle n R c t):=plan in
 (total b 0 0 t + Z.of_nat missing =? b) &&
 checked b n R (SmallWeights.table b R n) c 0 0 t.

Definition count k loss :=
  exists b,forall q,(b<=q)%nat -> exists xs:list nat,
     NoDup xs /\ (forall z,FourSites.reaches k q z <-> In z xs) /\
        (length xs + loss=k)%nat.
Theorem certified k cost plan :
     confirms (Z.of_nat k) cost plan=true -> count k cost.
Proof.
  destruct plan as [n R c t];cbn [confirms];rewrite andb_true_iff,Z.eqb_eq.
  intros [V G]. exists c;intros q Q.
  destruct (fixed_count _ _ _ _ _ (SmallWeights.certified k R n) q t G Q)
        as [xs [A [U T]]]. exists xs;split;[assumption|]. split;[assumption|lia].
Qed.
