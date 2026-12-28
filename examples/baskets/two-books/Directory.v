From Stdlib Require Import Arith Bool List Lia.
Require Import HeaderData Keep BookData TwoBooks IndexData.
Import ListNotations.

(* Natural identifier 0 is PriceLaw. The unused tail has no shared names. *)
Definition catalog (k : nat) : list nat :=
  match k with O => priced | S n => nth n restRows [] end.
Definition rowOK (xs : list nat) := forallb (fun i =>
  forallb (fun j => (i =? j) || touchB i j) xs) xs.
Definition otherOK (xs : list nat) :=
  rowOK xs && negb (existsb (Nat.eqb 34) xs && existsb (Nat.eqb 8) xs).

Lemma restSmall k : otherOK (nth k restRows []) = true.
Proof.
  assert (h : forallb otherOK restRows = true) by (vm_compute; reflexivity).
  destruct (Nat.lt_ge_cases k (length restRows)).
  - rewrite forallb_forall in h. apply h. now apply nth_In.
  - rewrite nth_overflow by assumption. reflexivity.
Qed.

Lemma fromEdge i j (e : link i j = true) : exists k, In i (catalog k) /\ In j (catalog k).
Proof.
  assert (h : forallb (fun y => forallb (fun x =>
       existsb (fun k => existsb (Nat.eqb x) (catalog k) && existsb (Nat.eqb y) (catalog k))
             (nth y memberships [])) (nth y prior [])) (ids 101) = true)
    by (vm_compute; reflexivity).
  unfold link,Edge in e. apply andb_true_iff in e as [lr hit].
  apply andb_true_iff in lr as [l u]. apply Nat.leb_le in l,u.
  apply existsb_exists in hit as [z [mem eq]]. apply Nat.eqb_eq in eq. subst z.
  rewrite forallb_forall in h. specialize (h j ltac:(unfold ids; apply in_seq; lia)).
  rewrite forallb_forall in h. specialize (h i mem).
  apply existsb_exists in h as [k [_ pair]]. apply andb_true_iff in pair as [a b].
  apply existsb_exists in a as [v [x ev]]. apply existsb_exists in b as [w [y ew]].
  apply Nat.eqb_eq in ev,ew. subst v w. exists k. auto.
Qed.

Theorem registerOK : Agrees catalog.
Proof.
  split. reflexivity. split.
  - intros [|k] m n. reflexivity. exfalso.
    pose proof (restSmall k) as h. unfold otherOK in h.
    apply andb_true_iff in h as [_ clash].
    assert (a : existsb (Nat.eqb 34) (nth k restRows []) = true)
      by (apply existsb_exists; exists 34; split; [exact m|reflexivity]).
    assert (b : existsb (Nat.eqb 8) (nth k restRows []) = true)
      by (apply existsb_exists; exists 8; split; [exact n|reflexivity]).
    rewrite a,b in clash. discriminate.
  - intros i j. split.
    + intro edge. split.
      * intro eq. exact (rejectsPair west i j (proj1 westWorks) edge (f_equal west eq)).
      * destruct edge as [e|e]. exact (fromEdge i j e).
        destruct (fromEdge j i e) as [k [h g]]. exists k. auto.
    + intros [ne [k [x y]]].
      assert (ok : rowOK (catalog k) = true).
      { destruct k. vm_compute. reflexivity.
        pose proof (restSmall k) as h. unfold otherOK in h.
        apply andb_true_iff in h. exact (proj1 h). }
      unfold rowOK in ok. rewrite forallb_forall in ok. specialize (ok i x).
      rewrite forallb_forall in ok. specialize (ok j y).
      apply orb_true_iff in ok as [eq|pair]. apply Nat.eqb_eq in eq. contradiction.
      exact (proj1 (orb_true_iff _ _) pair).
Qed.

Theorem sharedExact u v :
  (exists a b, Via 8 a /\ Via 34 b /\ forall k t, Dispute catalog a b k t <-> k=u /\ t=v)
  <-> u=0 /\ v=2.
Proof. exact (minimum catalog registerOK u v). Qed.

Theorem loneOwner a b (ha : Via 8 a) (hb : Via 34 b)
  (h : forall k t, Dispute catalog a b k t -> k=0 /\ t=2) :
  PriceHit a 34 /\ PriceHit b 8.
Proof. exact (singletonForcesOwners catalog registerOK a b ha hb h). Qed.

Definition Carries (k : nat) := exists f : Plan, NoDup (map f seven) /\ forall i, Possible i -> f i < k.
Definition rank7 i :=
 if i =? 8 then 0 else if i =? 24 then 1 else if i =? 26 then 2 else
 if i =? 28 then 3 else if i =? 33 then 4 else if i =? 34 then 5 else 6.
Theorem numberOfCodes k : Carries k <-> 7 <= k.
Proof.
  split.
  - intros [f [uniq fit]].
    assert (sub : incl (map f seven) (seq 0 k)).
    { intros i mem. apply in_map_iff in mem as [j [eq h]]. subst i.
      specialize (fit j (proj2 (alternatives j) h)). apply in_seq. lia. }
    pose proof (NoDup_incl_length uniq sub) as h. rewrite length_map,length_seq in h.
    exact h.
  - intro h. exists rank7. split.
    + change (NoDup [0;1;2;3;4;5;6]). exact (seq_NoDup 7 0).
    + intros i mem.
      assert (small : forallb (fun j => rank7 j <? 7) seven = true) by reflexivity.
      rewrite forallb_forall in small. specialize (small i (proj1 (alternatives i) mem)).
      apply Nat.ltb_lt in small. exact (Nat.lt_le_trans _ _ _ small h).
Qed.

Theorem width : Carries (2^3) /\ ~ Carries (2^2).
Proof. rewrite !numberOfCodes. vm_compute. lia. Qed.
