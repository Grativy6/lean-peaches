(* How many choices of decoder suffice before the graph is known?
   Use #061's bank theorem on the renaming-invariant codebooks. *)
From Stdlib Require Import List Arith Lia Bool.
Require Price.
Require Import Readers Neighbour VisibleRows FixedObserver Names Orientation CutAnswer.
Definition budget L n :=
  exists key:code (problem L 2)->nat,
     (forall f, valid L f -> key f<n) /\ routed (problem L 2) (valid L) key.

Section Price.
Variable L:Labels.
Lemma valid_opposite : valid L (fun g=>negb (leaf L g)).
Proof.
  split.
  - apply proper_iff;intros g h R. pose proof (opposite L _ _ R).
    destruct (leaf L g),(leaf L h);cbn;congruence.
  - intros g h T;now rewrite (same_leaf L g h T).
Qed.

Lemma fit : sound (problem L 2) (valid L).
Proof. intros f H;exact (proj1 H). Qed.
Lemma none_needed : length (names L)<7 -> budget L 1.
Proof.
  intro N;exists (fun _=>0);split;[intros;lia|apply routed_iff;split;[apply fit|]].
  intros f g _ _ _ x A;exfalso. pose proof (proj1 (activity L) (ex_intro _ x A));lia.
Qed.

Theorem one_iff : budget L 1 <-> length (names L)<7.
Proof.
  split;[|apply none_needed]. intros [k [N P]].
  destruct (lt_dec (length (names L)) 7) as [Y|Y];[assumption|].
  destruct (proj2 (activity L) ltac:(lia)) as [x X].
  apply routed_iff in P as [_ U].
  pose proof (correct_leaf L) as F;pose proof valid_opposite as G.
  pose proof (N _ F);pose proof (N _ G).
  pose proof (U _ _ F G ltac:(lia) _ X) as V0.
  change (leaf L x=negb (leaf L x)) in V0;destruct (leaf L x);discriminate.
Qed.

Lemma two : length (names L)<=7 -> budget L 2.
Proof.
  intro H. destruct (le_lt_dec 7 (length (names L))) as [T|T].
  - destruct (proj2 (activity L) T) as [x X].
    exists (fun f:code (problem L 2)=>if f x then 1 else 0). split;[intros f _;destruct (f x);lia|].
    apply routed_iff;split;[apply fit|].
    intros f g F G U y Y.
    pose proof (rigid L f _ _ H F X Y) as E.
    pose proof (rigid L g _ _ H G X Y) as D. unfold sign in E,D.
    destruct (leaf L x),(leaf L y),(f x),(g x),(f y),(g y);cbn in *;congruence.
  - destruct (none_needed T) as [k [A B]]. exists k;split;[intros;specialize (A _ H0);lia|assumption].
Qed.

Lemma at_least_four n : 8<=length (names L) -> budget L n -> 4<=n.
Proof.
  intros T [key [K V0]]. apply routed_iff in V0 as [_ V0].
  destruct (eight L T) as [x [y [X [Y P]]]].
  destruct (P false false) as [a [A [A1 A2]]],(P false true) as [b [B [B1 B2]]],
    (P true false) as [c [C [C1 C2]]],(P true true) as [d [D [D1 D2]]].
  assert (S:forall u v, valid L u -> valid L v -> u x<>v x \/ u y<>v y -> key u<>key v).
  { intros u v U V1 N E. specialize (V0 u v U V1 E). destruct N;apply H;apply V0;auto. }
  assert (K1:key a<>key b) by (apply S;auto;right;congruence).
  assert (K2:key a<>key c) by (apply S;auto;left;congruence).
  assert (K3:key a<>key d) by (apply S;auto;left;congruence).
  assert (K4:key b<>key c) by (apply S;auto;left;congruence).
  assert (K5:key b<>key d) by (apply S;auto;left;congruence).
  assert (K6:key c<>key d) by (apply S;auto;right;congruence).
  apply (Price.slots 4 n (fun i=>key (match i with 0=>a | 1=>b | 2=>c | _=>d end))).
  - intros [|[|[|i]]] _;apply K;assumption.
  - intros [|[|[|[|i]]]] [|[|[|[|j]]]] I J U;try reflexivity;try congruence;lia.
Qed.
Theorem two_iff : budget L 2 <-> length (names L)<=7.
Proof.
  split;[|apply two]. intro B. destruct (le_lt_dec (length (names L)) 7);[lia|].
  pose proof (at_least_four 2 ltac:(lia) B);lia.
Qed.
End Price.
