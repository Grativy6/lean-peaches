From Stdlib Require Import Arith Bool List Lia.
Require Import RunNames Printer Overlap ThirdChoice Board.
Import ListNotations.

Definition inside (z : Cell) := In (fst z) axis /\ In (snd z) axis.
Definition ink t (z : Cell) := path t (digit (fst z)) (digit (snd z)).
Definition clean (z : Cell) := clear 3 (digit (fst z)) (digit (snd z)).
Definition Closed t (s : Block) :=
  forall p, In p s -> inside p /\ clean p = true /\
    forall z, inside z -> ink t z = ink t p -> In z s.
Definition Fixed t (g : Block) :=
  forall z, In z g -> inside z /\ forall u, In u g -> ink t z = ink t u.
Definition Intact t (gs : Pattern) := forall g, In g gs -> Fixed t g.

Lemma axis_lt i : In i axis <-> i < 8.
Proof. change (In i (seq 0 8) <-> i < 8). rewrite in_seq. lia. Qed.

Lemma has_iff s z : has s z = true <-> In z s.
Proof.
  unfold has. rewrite existsb_exists. split.
  - intros [[i j] [m eq]]. apply andb_true_iff in eq as [x y].
    apply Nat.eqb_eq in x,y. simpl in x,y. subst i j.
    now rewrite <- surjective_pairing in m.
  - intro m. exists z. split. assumption. now rewrite !Nat.eqb_refl.
Qed.

Lemma opening t (ok : Correct three t) : Closed t board.
Proof.
  assert (test : forallb (fun p => (fst p <? 8) && (snd p <? 8) && clean p) board = true)
    by (vm_compute;reflexivity).
  assert (back : forallb (fun i => forallb (fun j =>
    negb (clean (i,j)) || has board (i,j)) axis) axis = true)
    by (vm_compute;reflexivity).
  intros p hp. rewrite forallb_forall in test. specialize (test p hp).
  apply andb_true_iff in test as [a c]. apply andb_true_iff in a as [l r].
  split. unfold inside. rewrite !axis_lt. split; now apply Nat.ltb_lt.
  split. assumption.
  intros [i j] [hi hj] eq.
  pose proof (proj2 (rectangle_law t (digit i) (digit j) (digit (fst p)) (digit (snd p)) eq)) as o.
  assert (valid : clean (i,j)=true).
  { unfold clean in *. unfold eqB in o. cbn [fst snd].
    rewrite <- (ok (digit i) (digit j)),o,(ok _ _). assumption. }
  rewrite forallb_forall in back. specialize (back i hi).
  rewrite forallb_forall in back. specialize (back j hj).
  rewrite valid in back. apply has_iff. exact back.
Qed.

Lemma pick_filter xs f : In (filter f xs) (picks xs).
Proof.
  induction xs as [|x xs ih]. now left.
  cbn [picks filter]. apply in_or_app. destruct (f x).
  - right. now apply in_map.
  - now left.
Qed.

Lemma choose_axis (pivot : nat) (inRange : In pivot axis) (avail accept : nat -> bool)
    (center : accept pivot = true)
    (live : forall j, In j axis -> accept j = true -> avail j = true) :
    exists xs, In xs (options pivot avail) /\ forall j, In j xs <-> In j axis /\ accept j = true.
Proof.
  set (rest:=filter (fun x => negb (x =? pivot) && avail x) axis).
  exists (pivot :: filter accept rest). split.
  - unfold options. apply in_map, pick_filter.
  - intros j. change (pivot=j \/ In j (filter accept rest) <-> In j axis /\ accept j=true).
    unfold rest. rewrite !filter_In. split.
    + intros [e|[[m _] h]]. now subst. auto.
    + intros [m h]. destruct (Nat.eq_dec pivot j) as [e|ne]. now left.
      right. split. split. assumption.
      apply andb_true_iff. split. apply negb_true_iff,Nat.eqb_neq. lia.
      now apply live. assumption.
Qed.

Lemma mem_tile x y z : In z (tile x y) <-> In (fst z) x /\ In (snd z) y.
Proof. destruct z. unfold tile. apply in_prod_iff. Qed.

Lemma swap t x y (h : ink t x = ink t y) : ink t (fst x,snd y) = ink t x.
Proof.
  exact (proj1 (rectangle_law t (digit (fst x)) (digit (snd x))
     (digit (fst y)) (digit (snd y)) h)).
Qed.

Lemma three_in t f g (sheets : Guaranteed three t three f g)
    p (c : clean p = true) r
    (all : forall z, inside z -> ink t z = ink t p -> In z r) : 3 <= length r.
Proof.
  set (entry:=fun i => (f (ink t p) i,g (ink t p) i)).
  pose proof (sheets (digit (fst p)) (digit (snd p)) c) as listed.
  assert (mem : forall i, i<3 -> In (entry i) r).
  { intros i hi. pose proof (proj1 listed i hi) as h. apply all.
    split; apply axis_lt. exact (proj1 (proj1 h)). exact (proj2 (proj1 h)).
    exact (proj2 (proj2 h)). }
  assert (inj : forall i j, i<3 -> j<3 -> entry i=entry j -> i=j).
  { intros i j hi hj eq. exact (proj2 listed i j hi hj (f_equal fst eq) (f_equal snd eq)). }
  assert (uniq : NoDup [entry 0;entry 1;entry 2]).
  { constructor.
    - intros [e|[e|bad]]. pose proof (inj 1 0 ltac:(lia) ltac:(lia) e). lia.
      pose proof (inj 2 0 ltac:(lia) ltac:(lia) e). lia. contradiction.
    - constructor. intros [e|bad]. pose proof (inj 2 1 ltac:(lia) ltac:(lia) e). lia. contradiction.
      constructor. simpl. auto. constructor. }
  assert (sub : incl [entry 0;entry 1;entry 2] r).
  { intros z [e|[e|[e|bad]]]; try contradiction; subst z; apply mem;lia. }
  exact (NoDup_incl_length uniq sub).
Qed.

Lemma peel t f g (h : Guaranteed three t three f g) s (stable : Closed t s) p (hp : In p s) :
    exists r, In r (here s p) /\ Fixed t r /\ Closed t (erase s r).
Proof.
  destruct (stable _ hp) as [[u v] [good whole]].
  destruct (choose_axis (fst p) u (fun i => has s (i,snd p))
    (fun i => ink t (i,snd p) =? ink t p) (Nat.eqb_refl _)
    ltac:(intros i hi z; apply has_iff, whole; [split; assumption|now apply Nat.eqb_eq]))
    as [x [hx X]].
  destruct (choose_axis (snd p) v (fun j => has s (fst p,j))
    (fun j => ink t (fst p,j) =? ink t p) (Nat.eqb_refl _)
    ltac:(intros i hi z; apply has_iff, whole; [split; assumption|now apply Nat.eqb_eq]))
    as [y [hy Y]].
  assert (onTile : forall z, In z (tile x y) -> inside z /\ ink t z = ink t p).
  { intros z m. apply mem_tile in m as [a b].
    apply X in a as [i ci]. apply Y in b as [j cj].
    apply Nat.eqb_eq in ci,cj. split. split;assumption.
    pose proof (swap t (fst z,snd p) (fst p,snd z) (eq_trans ci (eq_sym cj))) as eq.
    exact (eq_trans eq ci). }
  assert (all : forall z, inside z -> ink t z = ink t p -> In z (tile x y)).
  { intros z [i j] eq. apply mem_tile. split.
    - apply X. split. assumption. apply Nat.eqb_eq. exact (eq_trans (swap t z p eq) eq).
    - apply Y. split. assumption. apply Nat.eqb_eq. exact (swap t p z (eq_sym eq)). }
  exists (tile x y). split.
  - unfold here. apply filter_In. split.
    + apply in_flat_map. exists x. split. assumption. now apply in_map.
    + apply andb_true_iff. split. apply Nat.leb_le. exact (three_in t f g h p good _ all).
      rewrite forallb_forall. intros z m. apply has_iff. exact (whole z (proj1 (onTile z m)) (proj2 (onTile z m))).
  - split.
    + intros z m. split. exact (proj1 (onTile _ m)).
      intros w n. exact (eq_trans (proj2 (onTile _ m)) (eq_sym (proj2 (onTile _ n)))).
    + intros z hz. apply filter_In in hz as [mem absent].
      destruct (stable _ mem) as [i [c rest]]. split. assumption. split. assumption.
      intros w ok eq. apply filter_In. split. now apply rest.
      destruct (has (tile x y) w) eqn:e. 2: reflexivity. exfalso.
      apply has_iff in e. pose proof (all z i (eq_trans (eq_sym eq) (proj2 (onTile w e)))) as hit.
      apply has_iff in hit. rewrite hit in absent. discriminate.
Qed.

Theorem generated t f g (h : Guaranteed three t three f g)
    (n : nat) s (stable : Closed t s) :
    exists u, In u (patterns n s) /\ Intact t u.
Proof.
  revert s stable. induction n as [|d ih]; intros s stable.
  - exists []. split. now left. intros g' bad. contradiction.
  - destruct s as [|p s]. exists []. split. now left. intros g' bad. contradiction.
    destruct (peel t f g h _ stable p (or_introl eq_refl)) as [r [m [z rest]]].
    destruct (ih _ rest) as [gs [mg hg]].
    exists (r::gs). split.
    + change (In (r::gs) (flat_map (fun b => map (cons b) (patterns d (erase (p::s) b))) (here (p::s) p))).
      apply in_flat_map. exists r. split. assumption. now apply in_map.
    + intros block [e|hb]. now subst block. now apply hg.
Qed.
