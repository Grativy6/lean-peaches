(* A current suffix survives every stronger count test. The witness row
   may change each time. This captures persistent labels without assuming
   a root library. *)
From Stdlib Require Import PeanoNat Arith List Lia.
Require Import WidthCounts Suffixes PlanTree14 PlanTree46.
Require RowScale.
Open Scope nat_scope.

Definition present k l d n r := exists i,(n<=i /\ Nat.divide (2^d) (RowScale.ways i k)) /\ i mod 2^l=r.
Definition collection k l d n c := exists xs:list nat,
  length xs=c /\ NoDup xs /\ forall r, In r xs <-> present k l d n r.
Definition honest k l d n c := exists xs:list nat,
  length xs=c /\ NoDup xs /\ (forall r,In r xs <-> present k l d n r) /\
  forall j r, In r xs -> present k l (d+j) n r.

Lemma enumerate k l d n c : positions k l d n c -> collection k l d n c.
Proof. unfold collection,present,positions. apply listed. Qed.

Lemma cover k l d j n r : present k l (d+j) n r -> present k l d n r.
Proof.
  intros [i [[A B] C]]. exists i. split;[split;[exact A|]|exact C].
  eapply Nat.divide_trans;[|exact B]. rewrite Nat.pow_add_r. exists (2^j);nia.
Qed.
Lemma equal_count k l d n a b :
    collection k l d n a -> collection k l d n b -> a=b.
Proof.
  intros [xs [U [N I]]] [ys [V [M J]]].
  assert (L:incl xs ys) by (intros r T;apply J;now apply I).
  assert (R:incl ys xs) by (intros r T;apply I;now apply J).
  pose proof (NoDup_incl_length N L). pose proof (NoDup_incl_length M R). lia.
Qed.

Lemma no_merge k l d n c :
   honest k l d n c <-> forall j,collection k l (d+j) n c.
Proof.
  split.
  - intros [xs [U [N [I E]]]] j. exists xs. split;[exact U|]. split;[exact N|].
    intro r. split;[apply E|]. intro R. apply I. now apply (cover _ _ _ j).
  - intro H. pose proof (H 0) as P. rewrite Nat.add_0_r in P.
    destruct P as [xs [U [N I]]]. exists xs. split;[exact U|]. split;[exact N|].
    split;[exact I|]. intros j r R. destruct (H j) as [ys [V [M J]]].
    assert (L:incl ys xs).
    { intros x X. apply I. apply (cover _ _ _ j). now apply J. }
    apply J. apply (NoDup_length_incl M (l':=xs) ltac:(lia) L). exact R.
Qed.
Lemma bridge k t :
  (forall l d n c,positions k l d n c <-> at_width l d t=c) ->
  forall l d n c,collection k l d n c <-> at_width l d t=c.
Proof.
  intros E l d n c. split;[intro C|intro H;apply enumerate;now apply E].
  eapply equal_count;[apply enumerate;apply E;reflexivity|exact C].
Qed.
Lemma truth k t :
  (forall l d n c,positions k l d n c <-> at_width l d t=c) ->
  forall l d n c, honest k l d n c <-> forever t l d c.
Proof.
  intros E l d n c. rewrite no_merge. split;intros H j;[apply (proj1 (bridge _ _ E l _ n c))|apply (proj2 (bridge _ _ E l _ n c))];apply H.
Qed.

Definition return_after k c q := forall l d n,
  honest k l d n c <-> collection k l d n c /\ collection k l (d+q) n c.

Lemma forward k l d n c q : honest k l d n c ->
  collection k l d n c /\ collection k l (d+q) n c.
Proof.
  rewrite no_merge. intro H. split;[specialize (H 0);now rewrite Nat.add_0_r in H|apply H].
Qed.

Theorem pay14 q : return_after 14 12 q <-> 9<=q.
Proof.
  split.
  - intro T. destruct (le_dec 9 q) as [Y|Y];[exact Y|exfalso].
    apply (narrow plan14 4 3 12 5 12 bound14 ltac:(lia)).
    apply (proj1 (truth _ _ row14 4 3 0 12)). apply T. split;
      apply (bridge _ _ row14);apply cases14;right;unfold illusion14;lia.
  - intros H l d n. split;[apply forward|].
    rewrite (truth _ _ row14),!(bridge _ _ row14),!cases14.
    intros [[P|P] [Q|Q]];try exact P.
    + unfold illusion14 in P. exfalso. eapply (narrow _ l (d+q) _ 5 12 bound14);[lia|exact Q].
    + unfold illusion14 in *. lia.
Qed.

Theorem pay46 q : return_after 46 44 q <-> 2<=q.
Proof.
  split.
  - intro T. destruct (le_dec 2 q) as [Y|Y];[exact Y|exfalso].
    apply (narrow plan46 7 9 44 9 11 bound46 ltac:(lia)).
    apply (proj1 (truth _ _ row46 7 9 0 44)). apply T. split;
      apply (bridge _ _ row46);apply cases46;right;unfold illusion46;lia.
  - intros H l d n. split;[apply forward|].
    rewrite (truth _ _ row46),!(bridge _ _ row46),!cases46.
    intros [[P|P] [Q|Q]];try exact P.
    + unfold illusion46 in P. exfalso. eapply (narrow _ l (d+q) _ 9 11 bound46);[lia|exact Q].
    + unfold illusion46 in *. lia.
Qed.
