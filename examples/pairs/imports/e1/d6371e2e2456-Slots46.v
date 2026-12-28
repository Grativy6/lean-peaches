From Stdlib Require Import Arith Lia List.
Require Import AllEndings RowScale.
Import ListNotations.
Open Scope nat_scope.

Definition separate := forall x y, hit x 46 -> hit y 46 -> x<>93 -> y<>93 ->
    x mod 512=y mod 512 -> x=y.
Definition name n := if n=?93 then 512 else n mod 512.
Definition actual xs := NoDup xs /\ forall x, In x xs -> hit x 46.

Lemma distinct_names (sep:separate) xs : actual xs -> NoDup (map name xs).
Proof.
  intros [n h]. induction n as [|a xs fresh _ ih];cbn [map];[constructor|].
  constructor.
  - intro m. apply in_map_iff in m. destruct m as [x [e p]].
    apply fresh. assert (E:x=a).
    { pose proof (Nat.mod_upper_bound x 512 ltac:(lia)).
      pose proof (Nat.mod_upper_bound a 512 ltac:(lia)).
      unfold name in e. destruct (x=?93) eqn:X,(a=?93) eqn:A;
      try apply Nat.eqb_eq in X;try apply Nat.eqb_eq in A;try lia.
      apply Nat.eqb_neq in X,A. apply sep;auto;apply h;cbn;auto. }
    now rewrite <-E.
  - apply ih. intros x p. apply h;now right.
Qed.

Theorem cap_with : separate -> forall xs, actual xs -> length xs<=45.
Proof.
  intros sep xs h. pose proof (distinct_names sep _ h) as n.
  assert (m:incl (map name xs) (512::roster)).
  { intros z p. apply in_map_iff in p. destruct p as [x [<- px]].
    unfold name. destruct (x=?93);[now left|]. right. apply genuine. exact (proj2 h _ px). }
  pose proof (NoDup_incl_length n m) as B. rewrite length_map in B. exact B.
Qed.
