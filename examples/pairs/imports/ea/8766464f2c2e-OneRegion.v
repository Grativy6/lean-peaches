(* Count a leaf by integer division, including leaves beyond the last index. *)
From Stdlib Require Import ZArith Arith Lia Ring.
Require Import PolynomialRows SplitRows ScaledRows WordScale RawPrefix MixedTail
               BranchModel WordLifts ExactLists.
Open Scope bool_scope.
Open Scope Z_scope.

Definition fresh k a d c (y:Z) := y mod bits d=a /\ Z.of_nat c<y<=Z.of_nat k.
Definition initial a c := digit (a<=?Z.of_nat c).
Lemma fresh_count k a d c :
  0<=a<bits d -> Z.of_nat c<Z.of_nat k -> Z.of_nat c<a+bits d ->
  counts (fresh k a d c) ((Z.of_nat k-a)/bits d+1-initial a c).
Proof.
  intros A T B. set (n:=Z.of_nat k-a).
  assert (E:initial a c<=n/bits d+1).
  { assert (R:initial a c-1<=n/bits d).
    { apply Z.div_le_lower_bound;[apply positive|].
      unfold n,initial,digit;destruct (Z.leb_spec a (Z.of_nat c));nia. }
    lia. }
  assert (limit:forall i,initial a c<=i<=n/bits d <->
     Z.of_nat c<a+bits d*i<=Z.of_nat k).
  { intro i;split.
    - intro R. pose proof (Z.mul_div_le n (bits d) (positive d)) as L.
      unfold initial,digit in R;unfold n in *;destruct (Z.leb_spec a (Z.of_nat c));nia.
    - intro R;split.
      + unfold initial,digit;destruct (Z.leb_spec a (Z.of_nat c));nia.
      + apply Z.div_le_lower_bound;[apply positive|unfold n;lia]. }
  eapply relabel with (g:=fun y=>y/bits d);[apply span,E| |].
  - intros y [Y I];apply limit. rewrite <- (use_word _ _ _ Y);assumption.
  - intros i L;apply limit in L.
    assert (M:(a+bits d*i) mod bits d=a).
    { rewrite Z.mul_comm,Z.mod_add by apply nonzero;now apply Z.mod_small. }
    assert (W:(a+bits d*i)/bits d=i).
    { rewrite Z.mul_comm,Z.div_add by apply nonzero;rewrite Z.div_small by assumption;ring. }
    exists (a+bits d*i);split;[split;assumption|];split;[exact W|].
    intros w [R _] Y. rewrite <-Y;exact (use_word _ _ _ R).
Qed.

Definition portion k a d q z := seen k q z /\ z mod bits d=a.

Theorem at_width k a d l : pass (Z.of_nat k) a d l=true ->
   counts (portion k a d (width l)) (bill (Z.of_nat k) a d l).
Proof.
  intro J;destruct (passes _ _ _ _ J) as [A [L [C [K [E [P S0]]]]]].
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

Theorem beyond k a d l q : pass (Z.of_nat k) a d l=true -> (width l<=q)%nat ->
   counts (portion k a d q) (bill (Z.of_nat k) a d l).
Proof.
  intros J L;destruct (passes _ _ _ _ J) as [_ [[D _] [_ [_ [_ [_ S0]]]]]].
  eapply relabel with (g:=fun z=>z mod bits (width l));[apply at_width,J| |].
  - intros z [V M];split;[exact (down _ _ _ _ V L)|now rewrite view_more by lia].
  - intros y [V M]. pose proof (seen_range _ _ _ V) as R.
    destruct (S0 y M R) as [r F]. apply (which_word _ _ _ _ _ R F) in V.
    rewrite V in F. destruct (one_word _ _ _ _ q L R F) as [z [Z0 [E U]]].
    exists z;split.
    + split;[exact Z0|]. rewrite <-M,<-E,view_more by lia;reflexivity.
    + split;[exact E|]. intros w [W _];apply U,W.
Qed.
