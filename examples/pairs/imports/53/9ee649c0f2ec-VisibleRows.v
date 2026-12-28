(* A local description of conflict, using the game proved in #061.
   Keep the whole distance row in addition to the visible adjacency lists. *)
From Stdlib Require Import List Arith Lia Bool.
Require Import Readers Neighbour.
Import ListNotations.
Section Geometry.
Variable L:Labels.
Implicit Types (g h:Graph L) (o x y:V L).

Definition clash g h := edge (problem L 2) g h.
Definition acts g := active (problem L 2) g.
Definition same g h o := readAt L 2 g o=readAt L 2 h o.
Definition qualifies g o := test L (near L g) o 2=true.

Lemma rows g h o : same g h o -> forall x,dist L g o x=dist L h o x.
Proof.
  intros E x.
  assert (one:forall g,In (x,(dist L g o x,
    if dist L g o x<=?2 then near L g x else [])) (readAt L 2 g o)).
  { intro v;apply in_map_iff;exists x;split;[reflexivity|apply every]. }
  pose proof (one g) as I. unfold same in E;rewrite E in I.
  apply in_map_iff in I as [y [T _]]. inversion T;subst;auto.
Qed.

Lemma lists_same g h o x : same g h o -> dist L g o x<=2 ->
   near L g x=near L h x.
Proof.
  intros E P. pose proof (rows g h o E x).
  rewrite <- (visible L 2 g o x P). unfold same in E. rewrite E;apply visible;lia.
Qed.
Lemma visible_edge g h o x y : same g h o -> dist L g o x<=2 ->
    adj L g x y=adj L h x y.
Proof.
  intros E H. apply eq_true_iff_eq;rewrite <-!step,(lists_same g h o x E H);reflexivity.
Qed.
Lemma close_test g h o d : same g h o ->
    test L (near L g) o d=test L (near L h) o d.
Proof.
  unfold same;intro E. rewrite <- (local_hits L 2 (le_n _) g o d),
    <- (local_hits L 2 (le_n _) h o d),E;reflexivity.
Qed.
Lemma self g o : dist L g o o=0.
Proof. pose proof (shortest L g _ _ _ (Neighbour.zero L _ o));lia. Qed.
Lemma at_zero g o x : dist L g o x=0 -> x=o.
Proof.
  intro E;pose proof (walk L g o x) as R;rewrite E in R;inversion R;auto.
Qed.

Lemma tack g x y z n : route L (adj L g) x y n -> adj L g y z=true ->
    route L (adj L g) x z (S n).
Proof.
  intros R;induction R;intro B.
  - exact (more L _ _ _ _ _ B (Neighbour.zero L _ _)).
  - eapply more;[eassumption|now apply IHR].
Qed.
Lemma reverse_route g x y n : route L (adj L g) x y n -> route L (adj L g) y x n.
Proof.
  intro R;induction R;[constructor|]. eapply tack;[exact IHR|now rewrite sym].
Qed.
Lemma far_bound g o x y : adj L g x y=true -> dist L g o y<=S (dist L g o x).
Proof. intro A;apply shortest;exact (tack _ _ _ _ _ (walk L g o x) A). Qed.
Lemma down g o x : x<>o ->
   exists y,adj L g y x=true /\ dist L g o x=S (dist L g o y).
Proof.
  intro N;pose proof (reverse_route _ _ _ _ (walk L g o x)) as T.
  remember (dist L g o x) as n eqn:E. destruct n;[exfalso;apply N,(at_zero g o);auto|].
  inversion T as [|a y z d A R];subst.
  exists y. rewrite sym. split;[assumption|].
  pose proof (shortest L g _ _ _ (reverse_route _ _ _ _ R)).
  rewrite sym in A. pose proof (far_bound _ o _ _ A);lia.
Qed.
Lemma first_ring g o x : adj L g o x=true <-> dist L g o x=1.
Proof.
  split.
  - intros A. pose proof (far_bound _ o _ _ A);rewrite self in H.
    destruct (dist L g o x) eqn:D;[|lia].
    apply at_zero in D;subst;rewrite simple in A;discriminate.
  - intro D. assert (E:x<>o) by (intro;subst;rewrite self in D;lia).
    destruct (down g _ _ E) as [y [Y X]].
    assert (U:y=o) by (apply (at_zero g o);lia). now subst.
Qed.
Lemma second_ring g o x : 2<=dist L g o x ->
   exists z,dist L g o z=2.
Proof.
  remember (dist L g o x) as n. revert x Heqn.
  induction n as [|n I];[lia|]. intros x H J.
  destruct (Nat.eq_dec (S n) 2) as [D|D];[exists x;lia|].
  assert (N:x<>o) by (intro;subst;rewrite self in H;lia).
  destruct (down g _ _ N) as [y [_ V]];apply (I y);lia.
Qed.
End Geometry.
