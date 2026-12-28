From Stdlib Require Import Arith Bool List Lia.
Require Import HeaderData.
Import ListNotations.

(* The same snapshot as the Lean proof. B01 has index 1. The graph relates
   modules sharing a short law name. The two extractors are outside this proof. *)
Definition Plan := nat -> nat.
Definition ids (p : nat) := seq 1 p.
Definition stages := seq 7 95.
Definition Edge (p i j : nat) :=
  (1 <=? j) && (j <=? p) && existsb (Nat.eqb i) (nth j prior []).
Definition Proper (c : Plan) (p : nat) :=
  forall i j, Edge p i j = true -> c i <> c j.
Definition Fits (c : Plan) (p k : nat) :=
  forall i, 1 <= i -> i <= p -> c i < k.
Definition Keeps (c : Plan) := map c (ids 7) = first7.
Definition Owners (p : nat) :=
  filter (fun i => i <=? p) (if p <=? 34 then desk else exactGroup).
Definition price (p : nat) := length (Owners p).
Definition enough (e p : nat) := price p + if p =? e then 1 else 0.
Definition Via (e : nat) (c : Plan) :=
  Proper c 101 /\ Keeps c /\ forall p, 7 <= p -> p <= 101 -> Fits c p (enough e p).
Definition Room (e : nat) := exists c, Via e c.
Definition stamp (v : list nat) : Plan := fun i => nth i v 0.

Fixpoint apart (r : nat -> nat -> bool) (xs : list nat) : bool :=
  match xs with
  | [] => true
  | i::ys => forallb (r i) ys && apart r ys
  end.

Lemma count (r : nat -> nat -> bool) (c : Plan) (xs : list nat) (k : nat)
  (sound : forall i j, r i j = true -> c i <> c j)
  (allPairs : apart r xs = true)
  (small : forall i, In i xs -> c i < k) : length xs <= k.
Proof.
  assert (uniq : NoDup (map c xs)).
  { clear small. induction xs as [|x xs ih]. constructor.
    simpl in allPairs. apply andb_true_iff in allPairs as [h g].
    rewrite forallb_forall in h. simpl. constructor.
    - intro hit. apply in_map_iff in hit as [i [eq mem]].
      apply (sound x i (h i mem)). symmetry. assumption.
    - exact (ih g). }
  assert (inc : incl (map c xs) (seq 0 k)).
  { intros y h. apply in_map_iff in h as [i [eq mem]]. subst y.
    apply in_seq. specialize (small i mem). lia. }
  pose proof (NoDup_incl_length uniq inc) as h.
  rewrite length_map, length_seq in h. exact h.
Qed.

Definition bench (r : nat -> nat -> bool) (xs : list nat) p :=
  apart r xs && forallb (fun i => (1 <=? i) && (i <=? p)) xs.

Lemma lower (c : Plan) p k (lo : 7 <= p) (hi : p <= 101)
   (sep : Proper c p) (fit : Fits c p k) : price p <= k.
Proof.
  assert (h : forallb (fun n => bench (Edge n) (Owners n) n) stages = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in h. specialize (h p ltac:(unfold stages; apply in_seq; lia)).
  unfold bench in h. apply andb_true_iff in h as [a b].
  apply (count _ _ _ _ sep a). intros i hi'.
  rewrite forallb_forall in b. specialize (b i hi').
  apply andb_true_iff in b as [l u]. apply fit; now apply Nat.leb_le.
Qed.

Definition check e (c : Plan) :=
  forallb (fun j => forallb (fun i => negb (c i =? c j)) (nth j prior [])) (ids 101) &&
  forallb (fun i => c i =? nth (pred i) first7 0) (ids 7) &&
  forallb (fun p => forallb (fun i => c i <? enough e p) (ids p)) stages.

Lemma accepted (e : nat) (c : Plan) (h : check e c = true) : Via e c.
Proof.
  unfold check in h. apply andb_true_iff in h as [a b].
  apply andb_true_iff in a as [d f].
  split.
  - intros i j edge. unfold Edge in edge. apply andb_true_iff in edge as [lr z].
    apply andb_true_iff in lr as [lo hi]. apply Nat.leb_le in lo, hi.
    apply existsb_exists in z as [x [mem eq]]. apply Nat.eqb_eq in eq. subst x.
    rewrite forallb_forall in d. specialize (d j ltac:(unfold ids; apply in_seq; lia)).
    rewrite forallb_forall in d. specialize (d i mem).
    now apply Nat.eqb_neq, negb_true_iff.
  - split.
    + rewrite forallb_forall in f.
      assert (eq : map c (ids 7) = map (fun i => nth (pred i) first7 0) (ids 7)).
      { apply map_ext_in. intros i m. apply Nat.eqb_eq. exact (f i m). }
      exact eq.
    + intros p lo hi i l u.
      rewrite forallb_forall in b. specialize (b p ltac:(unfold stages; apply in_seq; lia)).
      rewrite forallb_forall in b. apply Nat.ltb_lt. apply b. unfold ids. apply in_seq. lia.
Qed.

Theorem earlyFits : Via 8 (stamp early).
Proof. apply accepted. vm_compute. reflexivity. Qed.
Theorem laterFits : Via 34 (stamp later).
Proof. apply accepted. vm_compute. reflexivity. Qed.

Lemma restrict (c : Plan) p (h : p <= 101) (sep : Proper c 101) : Proper c p.
Proof.
  intros i j hit. apply sep. unfold Edge in *.
  apply andb_true_iff in hit as [r rest]. apply andb_true_iff in r as [lo hi].
  apply Nat.leb_le in hi. rewrite lo, (proj2 (Nat.leb_le j 101) (Nat.le_trans j p 101 hi h)), rest.
  reflexivity.
Qed.

Theorem single (p k : nat) (lo : 7 <= p) (hi : p <= 101) :
  (exists c, Proper c p /\ Keeps c /\ Fits c p k) <-> price p <= k.
Proof.
  split.
  - intros [c [a [_ b]]]. exact (lower c p k lo hi a b).
  - intro le.
    assert (h : exists c e, p <> e /\ Via e c).
    { destruct (Nat.eq_dec p 8).
      - exists (stamp later),34. split. lia. exact laterFits.
      - exists (stamp early),8. split. assumption. exact earlyFits. }
    destruct h as [c [e [ne [a [b w]]]]].
    exists c. split. exact (restrict c p hi a). split. assumption.
    intros i l u. specialize (w p lo hi i l u). unfold enough in w.
    rewrite (proj2 (Nat.eqb_neq p e) ne), Nat.add_0_r in w.
    exact (Nat.lt_le_trans _ _ _ w le).
Qed.

Definition link := Edge 101.
Definition trial i j := link i j || ((i =? 6) && (j =? 8)).
Lemma forced (c : Plan) (sep : Proper c 101) (f : Fits c 8 3) : c 6 = c 8.
Proof.
  destruct (Nat.eq_dec (c 6) (c 8)) as [h|ne]; try assumption.
  assert (sound : forall i j, trial i j = true -> c i <> c j).
  { intros i j h. unfold trial in h. apply orb_true_iff in h as [a|a].
    exact (sep i j a). apply andb_true_iff in a as [x y].
    apply Nat.eqb_eq in x,y. subst. assumption. }
  pose proof (count trial c [3;4;6;8] 3 sound eq_refl
    ltac:(intros i hi; apply f; simpl in hi; lia)) as impossible.
  change (4 <= 3) in impossible. lia.
Qed.

Definition base12 := [3;4;10;11;14;15;16;18;21;23;27;33].
Lemma fresh (c : Plan) (sep : Proper c 101) (f : Fits c 34 12)
   j (which : j=35 \/ j=44) : ~ c j < 12.
Proof.
  intro h. assert (many : apart link (base12 ++ [j]) = true).
  { destruct which; subst; vm_compute; reflexivity. }
  assert (small : forall i, In i (base12 ++ [j]) -> c i < 12).
  { intros i hi. apply in_app_iff in hi as [a|a].
    - assert (b : forallb (fun x => (1 <=? x) && (x <=? 34)) base12 = true) by reflexivity.
      rewrite forallb_forall in b. specialize (b i a). apply andb_true_iff in b as [l u].
      apply f; now apply Nat.leb_le.
    - simpl in a. destruct a as [eq|bad]. now subst. contradiction. }
  pose proof (count link c _ _ sep many small) as impossible.
  change (13 <= 12) in impossible. lia.
Qed.

Definition fifteen := [3;4;8;16;23;24;26;28;33;34;35;42;44;47;50].
Definition forcedLink i j :=
  link i j || ((i =? 8) && link 6 j) ||
  ((1 <=? i) && (i <=? 34) && ((j =? 35) || (j =? 44))).

Theorem jam (c : Plan) (sep : Proper c 101) (a : Fits c 8 3)
    (b : Fits c 34 12) (d : Fits c 50 14) : False.
Proof.
  assert (sound : forall i j, forcedLink i j = true -> c i <> c j).
  { intros i j h. unfold forcedLink in h.
    apply orb_true_iff in h as [left|right].
    - apply orb_true_iff in left as [hit|both]. exact (sep i j hit).
      apply andb_true_iff in both as [eq edge]. apply Nat.eqb_eq in eq. subst i.
      rewrite <- (forced c sep a). exact (sep 6 j edge).
    - apply andb_true_iff in right as [lr which]. apply andb_true_iff in lr as [x y].
      apply Nat.leb_le in x,y. apply orb_true_iff in which.
      assert (z : j=35 \/ j=44) by (destruct which; [left|right]; now apply Nat.eqb_eq).
      intro eq. apply (fresh c sep b j z). rewrite <- eq. exact (b _ x y). }
  assert (all : bench forcedLink fifteen 50 = true) by (vm_compute;reflexivity).
  unfold bench in all. apply andb_true_iff in all as [pairs lim].
  assert (fit : forall i, In i fifteen -> c i < 14).
  { intros i hi. rewrite forallb_forall in lim. specialize (lim i hi).
    apply andb_true_iff in lim as [l u]. apply d; now apply Nat.leb_le. }
  pose proof (count forcedLink c fifteen 14 sound pairs fit) as bad.
  change (15 <= 14) in bad. lia.
Qed.

Theorem onlyTwo (e : nat) : Room e <-> e = 8 \/ e = 34.
Proof.
  split.
  - intros [c [sep [_ h]]].
    destruct (Nat.eq_dec e 8) as [a|a]. now left.
    destruct (Nat.eq_dec e 34) as [b|b]. now right.
    assert (size : forall p, 7 <= p -> p <= 101 -> e <> p -> Fits c p (price p)).
    { intros p l u ne. specialize (h p l u). unfold enough in h.
      rewrite (proj2 (Nat.eqb_neq p e) ltac:(lia)), Nat.add_0_r in h. assumption. }
    assert (d : Fits c 50 14).
    { destruct (Nat.eq_dec e 50) as [eq|ne].
      - pose proof (size 51 ltac:(lia) ltac:(lia) ltac:(lia)) as z.
        intros i l u. exact (z i l ltac:(lia)).
      - exact (size 50 ltac:(lia) ltac:(lia) ne). }
    exfalso. exact (jam c sep (size 8 ltac:(lia) ltac:(lia) a) (size 34 ltac:(lia) ltac:(lia) b) d).
  - intros [eq|eq]; subst e.
    + exists (stamp early). exact earlyFits.
    + exists (stamp later). exact laterFits.
Qed.

Theorem noPerfect : ~ Room 0.
Proof. rewrite onlyTwo. lia. Qed.
Theorem fullPrice (k : nat) :
  (exists c, Proper c 101 /\ Keeps c /\ Fits c 101 k) <-> 18 <= k.
Proof. exact (single 101 k ltac:(lia) ltac:(lia)). Qed.
Theorem noExtraBit : (2^1 < price 8 /\ price 8 + 1 <= 2^2) /\
  (2^3 < price 34 /\ price 34 + 1 <= 2^4).
Proof. vm_compute. lia. Qed.
