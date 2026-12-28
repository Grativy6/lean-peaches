From Stdlib Require Import NArith List Bool Lia PeanoNat.
Require Import Candidates Inspect.
Import ListNotations.
Open Scope N_scope.


(* A finite list of distinct possibilities needs at least as many message values. *)
Theorem capacity_law {A:Type} (l:list A) (d:NoDup l) (f:A->nat) (slots:nat)
    (bound:forall t, In t l -> (f t < slots)%nat)
    (separate:forall t s, In t l -> In s l -> f t=f s -> t=s) : (length l <= slots)%nat.
Proof.
  assert (nd:NoDup (map f l)).
  { induction d as [|x xs miss nd ih]. constructor.
    simpl. constructor.
    - intros i. apply in_map_iff in i. destruct i as [y [e j]].
      apply miss. rewrite (separate x y (or_introl eq_refl) (or_intror j) (eq_sym e)). exact j.
    - apply ih. intros t h. apply bound. right. exact h.
      intros t s i j. apply separate;right;assumption. }
  assert (sub:incl (map f l) (seq 0 slots)).
  { intros n hn. apply in_map_iff in hn. destruct hn as [t [<- i]].
    apply in_seq. specialize (bound t i). lia. }
  pose proof (NoDup_incl_length nd sub) as h. rewrite length_map,length_seq in h. exact h.
Qed.

Definition eqCode (a b:Code) : {a=b}+{a<>b}.
Proof. decide equality;apply N.eq_dec. Defined.

Fixpoint pos (x:Code) (l:list Code) : nat :=
  match l with []=>0%nat | y::ys=>if eqCode x y then 0%nat else S (pos x ys) end.
Theorem position_law (x:Code) (l:list Code) (i:In x l) :
  (pos x l < length l)%nat /\ nth_error l (pos x l)=Some x.
Proof.
  induction l as [|y ys ih]. contradiction.
  cbn [pos length]. destruct (eqCode x y) as [->|e].
  - split. lia. reflexivity.
  - assert (j:In x ys) by (destruct i as [i|i];congruence).
    destruct (ih j) as [b r]. split. lia. exact r.
Qed.

Definition compatible (u:N) (r:option N) (t:Code) :=
  if N.eqb (fst t) u then match r with None=>true | Some x=>existsb (N.eqb x) (rows t) end else false.
Definition choices (u:N) (r:option N) := filter (compatible u r) quartets.

Theorem choices_law (u:N) (r:option N) (t:Code) :
  In t (choices u r) <-> In t quartets /\ fst t=u /\ forall x,r=Some x -> In x (rows t).
Proof.
  unfold choices,compatible. rewrite filter_In.
  replace (if N.eqb (fst t) u then match r with None=>true | Some x=>existsb (N.eqb x) (rows t) end else false)
    with (N.eqb (fst t) u && match r with None=>true | Some x=>existsb (N.eqb x) (rows t) end)
    by (destruct (N.eqb (fst t) u);reflexivity).
  rewrite andb_true_iff,N.eqb_eq.
  destruct r as [m|].
  - rewrite existsb_exists. split.
    + intros [i [e [y [j eq]]]]. apply N.eqb_eq in eq. subst y.
      split. exact i. split. exact e. intros x hx. inversion hx;subst;assumption.
    + intros [i [e h]]. split. exact i. split. exact e. exists m. split. apply h. reflexivity. apply N.eqb_refl.
  - split. intros [i [e _]]. split. exact i. split. exact e. intros x h. discriminate.
    intros [i [e _]]. auto.
Qed.

Theorem distinct_law (u:N) (r:option N) : NoDup (choices u r).
Proof. apply NoDup_filter. exact (proj1 Inspect.totals_law). Qed.

Theorem bare_law (u:N) : length (choices u None)=multiplicity u.
Proof.
  unfold choices,compatible,multiplicity. f_equal. apply filter_ext. intros t. destruct (N.eqb (fst t) u);reflexivity.
Qed.
Theorem width_law (b:nat) : (5<=2^b <-> 3<=b)%nat.
Proof.
  split;intros h.
  - destruct (Nat.leb_spec0 3 b) as [a|a]. exact a.
    pose proof (Nat.pow_le_mono_r 2 b 2 (ltac:(lia)) (ltac:(lia))). cbn in H. lia.
  - pose proof (Nat.pow_le_mono_r 2 3 b (ltac:(lia)) h). exact (Nat.le_trans 5 8 _ (ltac:(lia)) H).
Qed.
Theorem pair_law (b:nat) : (2<=2^b <-> 1<=b)%nat.
Proof. change (2^1<=2^b <-> 1<=b)%nat. symmetry. apply Nat.pow_le_mono_r_iff. lia. Qed.
