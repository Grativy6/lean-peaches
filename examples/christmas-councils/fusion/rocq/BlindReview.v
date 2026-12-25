From Stdlib Require Import Arith Lia.
Require Import Capacity Labels.

(* The Blind Review.  A natural-number description of the experiment.
   Observer L knows the leader i. Observer R knows the run of r-1
   followers starting just after j. No name occurs twice. Each observer
   sends one label computed only from their observation. No votes,
   private common input or links between observers are available. *)
Definition Hits (n r i j : nat) : Prop :=
  exists d, 1 <= d /\ d < r /\ (j+d=i \/ j+d=n+i).

Definition Exact (n r : nat) (a b : nat -> nat) (test : nat -> nat -> bool) :=
  forall i j, i < n -> j < n -> ~ Hits n r i j ->
    (test (a i) (b j) = true <-> i = j).

Definition Protocol (n r u v : nat) : Prop :=
  exists (a b : nat -> nat) (test : nat -> nat -> bool),
  (forall i, i < n -> a i < u) /\
  (forall j, j < n -> b j < v) /\ Exact n r a b test.

Definition Spaced (n h : nat) (c : nat -> nat) :=
  forall i j, i < j -> j < n -> c i = c j -> h <= j-i /\ h <= n+i-j.

(* Exactly the two ways a proposed leader can already be a follower. *)
Lemma occupied n r i j (hi : i < n) (hj : j < n) (hn : r <= n) :
  Hits n r i j <-> (j < i /\ i-j < r) \/ (i < j /\ n+i-j < r).
Proof.
  unfold Hits. split.
  - intros [d [hd [hr E]]]. lia.
  - intros [[p q]|[p q]].
    + exists (i-j). lia.
    + exists (n+i-j). lia.
Qed.

(* Every proper pair i,i must be accepted. A feasible off-diagonal
   (i,j) would have to be rejected. Changing just one local input
   therefore has to change that observer's message. *)
Lemma distinguish n r a b test (hr : r <= n) (ok : Exact n r a b test)
    i j (hi : i<n) (hj : j<n) (ne : i<>j) (possible : ~ Hits n r i j) :
    a i <> a j /\ b i <> b j.
Proof.
  assert (yes : forall x, x < n -> test (a x) (b x) = true).
  { intros x hx. apply (ok x x hx hx).
    - rewrite occupied by lia. lia.
    - reflexivity. }
  assert (reject : test (a i) (b j) <> true).
  { intro e. exact (ne (proj1 (ok i j hi hj possible) e)). }
  split; intro e; apply reject.
  - rewrite e. apply yes. assumption.
  - rewrite <- e. apply yes. assumption.
Qed.

Theorem notes_spaced n r a b test (hr : r <= n) (ok : Exact n r a b test) :
  Spaced n (n+1-r) a /\ Spaced n (n+1-r) b.
Proof.
  assert (both : forall i j, i < j -> j < n -> a i = a j \/ b i = b j ->
          n+1-r <= j-i /\ n+1-r <= n+i-j).
  { intros i j lt hj he.
    split; apply Nat.nlt_ge; intro bad.
    - assert (good : ~ Hits n r i j) by (rewrite occupied by lia; lia).
      destruct (distinguish n r a b test hr ok i j ltac:(lia) hj ltac:(lia) good).
      destruct he; congruence.
    - assert (good : ~ Hits n r j i) by (rewrite occupied by lia; lia).
      destruct (distinguish n r a b test hr ok j i hj ltac:(lia) ltac:(lia) good).
      destruct he; congruence. }
  split; intros i j hi hj e; apply both; auto.
Qed.

Lemma compare_spaced n r c (hn : r <= n) (sp : Spaced n (n+1-r) c) :
    Exact n r c c Nat.eqb.
Proof.
  intros i j hi hj possible. rewrite Nat.eqb_eq. split.
  - intro e. destruct (Nat.lt_trichotomy i j) as [lt|[eq|gt]].
    + destruct (sp i j lt hj e). rewrite occupied in possible by lia. lia.
    + exact eq.
    + destruct (sp j i gt hi (eq_sym e)). rewrite occupied in possible by lia. lia.
  - intros ->. reflexivity.
Qed.

Theorem review_iff n r u v (hr : 2 <= r) (hn : r <= n) :
    Protocol n r u v <-> n <= u * (n / (n+1-r)) /\ n <= v * (n / (n+1-r)).
Proof.
  assert (hh : 1 <= n+1-r <= n) by lia.
  split.
  - intros [a [b [test [ha [hb ok]]]]].
    destruct (notes_spaced n r a b test hn ok) as [A B].
    exact (conj (capacity n _ u a hh ha A) (capacity n _ v b hh hb B)).
  - intros [hu hv].
    assert (small : n <= Nat.min u v * (n / (n+1-r))).
    { destruct (le_dec u v) as [le|gt].
      - rewrite Nat.min_l by lia. exact hu.
      - rewrite Nat.min_r by lia. exact hv. }
    destruct (labels n _ (Nat.min u v) hh small) as [c [bound space]].
    exists c,c,Nat.eqb. split.
    + intros i hi. specialize (bound i hi). lia.
    + split.
      * intros j hj. specialize (bound j hj). lia.
      * exact (compare_spaced n r c hn space).
Qed.

Definition minimum (n r : nat) := (n-1) / (n / (n+1-r)) + 1.

Lemma minimum_spec n r m (hr : 2 <= r) (hn : r <= n) :
  minimum n r <= m <-> n <= m * (n / (n+1-r)).
Proof.
  unfold minimum. set (q := n / (n+1-r)).
  assert (qp : 0 < q) by (unfold q; apply Nat.div_str_pos; lia).
  split; intro h.
  - pose proof (Nat.div_mod (n-1) q ltac:(lia)).
    pose proof (Nat.mod_upper_bound (n-1) q ltac:(lia)).
    pose proof (Nat.mul_le_mono_r _ _ q h). nia.
  - assert (x : (n-1)/q < m).
    { apply Nat.Div0.div_lt_upper_bound; nia. }
    lia.
Qed.

Theorem minimum_iff n r u v (hr : 2 <= r) (hn : r <= n) :
    Protocol n r u v <-> minimum n r <= u /\ minimum n r <= v.
Proof.
  rewrite !minimum_spec by lia. apply review_iff; assumption.
Qed.

Theorem full_iff n r (hr : 2 <= r) (hn : r <= n) :
  minimum n r = n <-> 2*r <= n+1.
Proof.
  split.
  - intro eq. apply Nat.nlt_ge. intro lt.
    assert (two : 2 <= n / (n+1-r)) by (apply Nat.div_le_lower_bound; lia).
    assert (bound : minimum n r <= n-1).
    { apply minimum_spec; try lia. nia. }
    lia.
  - intro wide.
    assert (one : n / (n+1-r) = 1) by (symmetry; apply Nat.div_unique with (r:=r-1); lia).
    unfold minimum. rewrite one, Nat.div_1_r. lia.
Qed.

Theorem public_names n r a b test (hr : r <= n) (wide : 2*r <= n+1)
    (ok : Exact n r a b test) :
  forall i j, i < n -> j < n -> a i = a j \/ b i = b j -> i = j.
Proof.
  destruct (notes_spaced n r a b test hr ok) as [la lb].
  intros i j hi hj [eq|eq]; destruct (Nat.lt_trichotomy i j) as [lt|[e|gt]]; try assumption.
  - specialize (la i j lt hj eq). lia.
  - specialize (la j i gt hi (eq_sym eq)). lia.
  - specialize (lb i j lt hj eq). lia.
  - specialize (lb j i gt hi (eq_sym eq)). lia.
Qed.

Corollary four_names u v : Protocol 4 3 u v <-> 2 <= u /\ 2 <= v.
Proof. exact (minimum_iff 4 3 u v ltac:(lia) ltac:(lia)). Qed.

Corollary five_names u v : Protocol 5 3 u v <-> 5 <= u /\ 5 <= v.
Proof. exact (minimum_iff 5 3 u v ltac:(lia) ltac:(lia)). Qed.

Example old_rule_fails :
   Hits 4 3 0 2 /\ ~ Hits 5 3 0 2 /\ 0 <> 2 /\ 0 mod 2 = 2 mod 2.
Proof. rewrite !occupied by lia. cbn. lia. Qed.
