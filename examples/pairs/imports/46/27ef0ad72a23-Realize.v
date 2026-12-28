(* Build the named graph, including genuine shortest distances. A supplied
   height can bound the search, but does not take the place of a shortest path. *)
From Stdlib Require Import List Arith Lia Bool.
Require Import Readers Neighbour Names VisibleRows.
Import ListNotations.
Section Paths.
Variable D:Labels.
Variable E:V D->V D->bool.
Implicit Types (x y z o:V D).

Fixpoint exact_len n x y :=
  match n with
  | O=> if eqV D x y then true else false
  | S m=>existsb (fun z=>E x z && exact_len m z y) (names D)
  end.
Lemma checks n x y : exact_len n x y=true <-> route D E x y n.
Proof.
  revert x y;induction n;intros x y;cbn [exact_len].
  - split;[destruct (eqV D x y);[subst;constructor|discriminate]|].
    intro R;inversion R;subst;destruct (eqV D y y);congruence.
  - rewrite existsb_exists;split.
    + intros [z [_ C]];rewrite andb_true_iff,IHn in C;destruct C as [P Q];exact (more _ _ _ _ _ _ P Q).
    + intro R;inversion R as [|x' z y' d U V0];subst.
      exists z;rewrite andb_true_iff,IHn;auto using every.
Qed.
Fixpoint first_true n (f:nat->bool) :=
  match n with
  | O=>0
  | S m=>if f 0 then 0 else S (first_true m (fun i=>f (S i)))
  end.
Lemma earliest n f k : k<=n -> f k=true ->
   f (first_true n f)=true /\ forall j, f j=true -> first_true n f<=j.
Proof.
  revert f k;induction n;intros f k K R;[replace k with 0 in R by lia;split;[exact R|intros;apply Nat.le_0_l]|].
  cbn [first_true];destruct (f 0) eqn:T.
  - auto using Nat.le_0_l.
  - destruct k;[congruence|].
    destruct (IHn (fun i=>f (S i)) k ltac:(lia) R) as [A B].
    split;[exact A|]. intros [|j] H;[congruence|]. apply le_n_S;apply B,H.
Qed.
Lemma together x y z n m : route D E x y n -> route D E y z m -> route D E x z (n+m).
Proof.
  intros A B;induction A;[assumption|cbn;apply (more _ _ _ _ _ _ H);auto].
Qed.
Lemma reverse (swap:forall x y,E x y=E y x) x y n :
    route D E x y n -> route D E y x n.
Proof.
  intro R;induction R;[constructor|].
  rewrite <-Nat.add_1_r;eapply together;[exact IHR|].
  eapply more;[rewrite swap;eassumption|constructor].
Qed.

Definition sight o (H:V D->nat) :=
  H o=0 /\ (forall x y,E x y=true -> H y<=S (H x)) /\
    forall x,x<>o -> exists y,E y x=true /\ H y<H x.
Lemma climbs o H : sight o H -> forall x,exists d,route D E o x d /\ d<=H x.
Proof.
  intros [A [B C]] x.
  assert (step:forall m z,H z<=m -> exists d,route D E o z d /\ d<=H z).
  { induction m as [|m I];intros z Z;destruct (eqV D z o) as [->|N].
    - exists 0;split;[constructor|lia].
    - destruct (C z N) as [y [_ W]];lia.
    - exists 0;split;[constructor|lia].
    - destruct (C z N) as [y [Y W]].
      destruct (I y ltac:(lia)) as [j [R L]].
      exists (j+1);split;[eapply together;[exact R|eapply more;[exact Y|constructor]]|lia]. }
  apply (step (H x));lia.
Qed.
Lemma bounds x y n (H:V D->nat) : (forall a b,E a b=true -> H b<=S (H a)) ->
     route D E x y n -> H y<=H x+n.
Proof.
  intros T R;induction R;[lia|]. specialize (T _ _ H0);lia.
Qed.
Lemma shortest_rows (swap:forall x y,E x y=E y x) o H : sight o H ->
    exists d:V D->V D->nat,
        (forall x y,route D E x y (d x y)) /\ (forall x y m, route D E x y m -> d x y<=m).
Proof.
  intro T. set (d:=fun x y=>first_true (H x+H y) (fun i=>exact_len i x y)).
  assert (R:forall x y,route D E x y (d x y) /\ forall j,route D E x y j -> d x y<=j).
  { intros x y. destruct (climbs _ _ T x) as [i [X A]],(climbs _ _ T y) as [j [Y B]].
    pose proof (together _ _ _ _ _ (reverse swap _ _ _ X) Y) as P.
    destruct (earliest (H x+H y) (fun i=>exact_len i x y) (i+j) ltac:(lia)
        (proj2 (checks _ _ _) P)) as [G L].
    split;[apply checks;exact G|intros z Z;apply L,checks,Z]. }
  exists d;split;[intros;apply R|intros;apply R;assumption].
Qed.
End Paths.
