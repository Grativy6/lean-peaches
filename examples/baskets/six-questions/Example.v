From Stdlib Require Import Arith Bool List Lia.
Require Import RunNames Printer Overlap ThirdChoice Board Grouping Bottleneck Six ShowAnother.
Import ListNotations.

Definition bucket (t : Plan) (q : nat) : Block :=
  filter (fun z => ink t z =? q) board.
Definition atIndex t q i := nth i (bucket t q) (0,0).
Definition Plenty t m := forall a b, clear 3 a b = true -> m <= length (bucket t (path t a b)).

Lemma bucket_iff t q (z : Cell) :
   In z (bucket t q) <-> OnPath 3 t q (fst z) (snd z).
Proof.
  assert (test : forallb (fun p => (fst p <? 8) && (snd p <? 8) && clean p) board = true)
    by (vm_compute;reflexivity).
  assert (back : forallb (fun i => forallb (fun j =>
    negb (clean (i,j)) || has board (i,j)) axis) axis = true)
    by (vm_compute;reflexivity).
  unfold bucket. rewrite filter_In, Nat.eqb_eq. split.
  - intros [mem eq]. rewrite forallb_forall in test. specialize (test z mem).
    apply andb_true_iff in test as [lr good]. apply andb_true_iff in lr as [a b].
    apply Nat.ltb_lt in a,b. exact (conj (conj a b) (conj good eq)).
  - intros [[a b] [c e]]. split. 2:exact e.
    rewrite forallb_forall in back.
    specialize (back (fst z) (proj2 (axis_lt _) a)). rewrite forallb_forall in back.
    specialize (back (snd z) (proj2 (axis_lt _) b)). rewrite <- surjective_pairing in back.
    change (clean z = true) in c. rewrite c in back. apply has_iff. exact back.
Qed.

Lemma injectCells (v : nat -> Cell) (m : nat) (inj : forall i j, i<m -> j<m -> v i=v j -> i=j)
    l (small : forall i, In i l -> i<m) (nd : NoDup l) : NoDup (map v l).
Proof.
  induction nd as [|x xs fresh _ ih]. constructor. simpl. constructor.
  - intro bad. apply in_map_iff in bad as [j [e mj]].
    assert (same : j=x) by exact (inj _ _ (small _ (or_intror mj)) (small _ (or_introl eq_refl)) e).
    now subst j.
  - apply ih. intros i hi. apply small. now right.
Qed.

Lemma boardUnique : NoDup board.
Proof.
  unfold board. repeat (apply NoDup_cons; [rewrite <- has_iff; vm_compute; discriminate|]).
  exact (NoDup_nil _).
Qed.

Lemma uniqueBucket t q : NoDup (bucket t q).
Proof. apply NoDup_filter. exact boardUnique. Qed.

Local Opaque bucket.

Lemma cell_eq (z u : Cell) : fst z = fst u -> snd z = snd u -> z = u.
Proof. destruct z,u. simpl. intros -> ->. reflexivity. Qed.

Theorem cardinal t m : (exists f g, Guaranteed 3 t m f g) <-> Plenty t m.
Proof.
  split.
  - intros [f [g sheets]] a b good.
    set (q:=path t a b). set (v:=fun i => (f q i,g q i)).
    pose proof (sheets a b good) as listed.
    assert (inj : forall i j, i<m -> j<m -> v i=v j -> i=j).
    { intros i j hi hj e. exact (proj2 listed i j hi hj (f_equal fst e) (f_equal snd e)). }
    assert (bound : forall i, In i (seq 0 m) -> i<m)
      by (intros i h; apply in_seq in h;lia).
    pose proof (injectCells v m inj _ bound (seq_NoDup m 0)) as nd.
    assert (sub : incl (map v (seq 0 m)) (bucket t q)).
    { intros z mem. apply in_map_iff in mem as [i [eq h]]. subst z.
      apply bucket_iff. exact (proj1 listed _ (bound _ h)). }
    pose proof (NoDup_incl_length nd sub) as lim.
    rewrite length_map,length_seq in lim. exact lim.
  - intro h.
    exists (fun q i => fst (atIndex t q i)), (fun q i => snd (atIndex t q i)).
    intros a b good. set (q:=path t a b).
    assert (lim : forall i, i<m -> i < length (bucket t q)).
    { intros i hi. exact (Nat.lt_le_trans _ _ _ hi (h a b good)). }
    split.
    + intros i hi. apply (proj1 (bucket_iff t q (atIndex t q i))).
      unfold atIndex. apply nth_In. exact (lim i hi).
    + intros i j hi hj ea eb.
      assert (nd : NoDup (bucket t q)) by apply uniqueBucket.
      apply (proj1 (NoDup_nth _ (0,0)) nd i j (lim _ hi) (lim _ hj)).
      exact (cell_eq (atIndex t q i) (atIndex t q j) ea eb).
Qed.

Definition selection (budget : nat) (rule : nat -> Prop) :=
  exists t, depth t <= budget /\ Correct 3 t /\
    forall a b, clear 3 a b = true ->
      let n:=length (bucket t (path t a b)) in
      0 < n /\ rule n.
Definition reserve (budget m : nat) :=
  exists t, depth t <= budget /\ Correct 3 t /\ exists f g, Guaranteed 3 t m f g.
Definition announced budget k := selection budget (fun n => ShowAnother.Fixed n k).
Definition privateChoice budget k := selection budget (fun n => ShowAnother.Unseen n k).

Lemma convertRule (rule : nat -> Prop) m (p : 0<m)
    (e : forall n, 0<n -> (rule n <-> m <= n)) b : selection b rule <-> reserve b m.
Proof.
  split.
  - intros [t [d [c h]]]. exists t. split. assumption. split. assumption.
    apply (proj2 (cardinal t m)). intros a u ok. destruct (h a u ok) as [x y].
    exact (proj1 (e _ x) y).
  - intros [t [d [c r]]]. exists t. split. assumption. split. assumption.
    intros a u ok. pose proof (proj1 (cardinal t m) r a u ok) as bound.
    pose proof (Nat.lt_le_trans _ _ _ p bound) as pos. split. assumption.
    exact (proj2 (e _ pos) bound).
Qed.

Theorem posted b k : announced b (S k) <-> reserve b (S k + S k).
Proof. apply convertRule. lia. intros n h. exact (ShowAnother.split_law n k h). Qed.
Theorem unmarked b k : privateChoice b (S k) <-> reserve b (S (S k)).
Proof. apply convertRule. lia. intros n h. exact (ShowAnother.hidden_law n k h). Qed.

Theorem privateTwo b : privateChoice b 2 <-> 6 <= b.
Proof.
  rewrite (unmarked b 1).
  refine (iff_trans _ (six_law b)).
  split.
  - intros [t [d [c [f [g h]]]]]. exists t,f,g. exact (conj d (conj c h)).
  - intros [t [f [g [d [c h]]]]]. exists t. split. assumption. split. assumption.
    now exists f,g.
Qed.

Theorem publicTwo b : ~ announced b 2.
Proof.
  intro h. destruct (proj1 (posted b 1) h) as [t [_ [c [f [g z]]]]].
  apply (proj2 tight_law). exists t,f,g. exact (conj c z).
Qed.
