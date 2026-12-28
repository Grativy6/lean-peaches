From Stdlib Require Import Arith Bool List Lia.
Require Import RunNames Printer Overlap ThirdChoice Board Grouping.
Import ListNotations.

Definition node (s : bool) f k := if s then askA f k else askB f k.
Definition input s (f : Profile -> bool) z := f (digit (coord s z)).
Definition Good t (x : list nat) :=
  forall i, In i x -> forall j, In j x ->
    outcome t (digit i) (digit (7-j)) = clean (i,7-j).
Definition Domain (x : list nat) := NoDup x /\ incl x axis.
Definition Slice (q : Cell -> bool) s f :=
  forall z, inside z -> q z = input s f z.

Lemma zero_out t (h : depth t = 0) a b c d :
    outcome t a b = outcome t c d.
Proof. destruct t; try reflexivity; discriminate. Qed.

Lemma is_small t (h : depth t <= 1) :
    (forall a b c, outcome t a b = outcome t a c) \/
    (forall a b c, outcome t a c = outcome t b c).
Proof.
  destruct t as [v|f k|f k]. left. reflexivity.
  - left. intros a b c. cbn [outcome]. apply zero_out.
    cbn [depth] in h. destruct (f a); lia.
  - right. intros a b c. cbn [outcome]. apply zero_out.
    cbn [depth] in h. destruct (f c); lia.
Qed.

Lemma short t x (domain : Domain x) (ok : Good t x) (h : depth t <= 1) :
    length x <= 1.
Proof.
  assert (diag : forallb (fun i => clean (comp i)) axis = true) by (vm_compute;reflexivity).
  assert (cross : forallb (fun i => forallb (fun j =>
     negb (clean (i,7-j) && clean (j,7-i)) || (i =? j)) axis) axis = true)
    by (vm_compute;reflexivity).
  destruct domain as [unique sub].
  assert (yes : forall i, In i x -> outcome t (digit i) (digit (7-i)) = true).
  { intros i mem. rewrite (ok i mem i mem).
    rewrite forallb_forall in diag. exact (diag i (sub i mem)). }
  assert (same : forall i j, In i x -> In j x -> clean (i,7-j) = true).
  { intros i j a b. rewrite <- (ok i a j b). destruct (is_small t h) as [l|r].
    - now rewrite (l _ _ (digit (7-i))), (yes i a).
    - now rewrite (r _ (digit j) _), (yes j b). }
  assert (one : forall i j, In i x -> In j x -> i=j).
  { intros i j a b. rewrite forallb_forall in cross. specialize (cross i (sub _ a)).
    rewrite forallb_forall in cross. specialize (cross j (sub _ b)).
    rewrite (same i j a b),(same j i b a) in cross.
    apply Nat.eqb_eq. exact cross. }
  destruct x as [|i xs]. simpl. lia.
  assert (few : incl (i::xs) [i]).
  { intros j m. left. exact (one i j (or_introl eq_refl) m). }
  exact (NoDup_incl_length unique few).
Qed.

Lemma insideComp i (h : In i axis) : inside (comp i).
Proof. split. exact h. apply axis_lt. cbn [comp snd]. lia. Qed.

Lemma domPart x (h : Domain x) q v : Domain (part q v x).
Proof.
  split. apply NoDup_filter. exact (proj1 h).
  intros i m. apply filter_In in m. exact (proj2 h _ (proj1 m)).
Qed.

Lemma sizes q x : length (part q true x) + length (part q false x) = length x.
Proof.
  unfold part. induction x as [|i xs ih]. reflexivity.
  cbn [filter]. destruct (q (comp i)); cbn [Bool.eqb length]; lia.
Qed.

Lemma follows s f k x (domain : Domain x) (ok : Good (node s f k) x)
    q (l : Slice q s f) v : Good (k v) (part q v x).
Proof.
  intros i m j n. apply filter_In in m as [hi a]. apply filter_In in n as [hj b].
  pose proof (ok i hi j hj) as g.
  rewrite Bool.eqb_true_iff in a,b.
  rewrite (l _ (insideComp i (proj2 domain _ hi))) in a.
  rewrite (l _ (insideComp j (proj2 domain _ hj))) in b.
  destruct s; cbn [input coord comp fst snd] in a,b; cbn [node outcome] in g.
  - change (f (digit i)=v) in a. now rewrite a in g.
  - change (f (digit (7-j))=v) in b. now rewrite b in g.
Qed.

Lemma below s f k d (h : depth (node s f k) <= S d) v : depth (k v) <= d.
Proof. destruct s,v; cbn [node depth] in h; lia. Qed.

Theorem capacity d : forall t x, Domain x -> Good t x -> depth t <= S d -> length x <= 2^d.
Proof.
  induction d as [|d ih]; intros t x domain ok h.
  - exact (short t x domain ok h).
  - assert (step : forall s f k, Good (node s f k) x -> depth (node s f k) <= S (S d) ->
      length x <= 2 ^ S d).
    { intros s f k works budget.
      assert (half : forall v, length (part (input s f) v x) <= 2^d).
      { intro v. exact (ih (k v) _ (domPart _ domain _ v)
           (follows s f k x domain works _ (fun _ _ => eq_refl) v)
           (below _ _ _ _ budget v)). }
      pose proof (half true). pose proof (half false). pose proof (sizes (input s f) x).
      rewrite Nat.pow_succ_r by lia. lia. }
    destruct t as [v|f k|f k].
    + pose proof (short (leaf v) x domain ok ltac:(cbn [depth];lia)).
      pose proof (Nat.pow_nonzero 2 (S d) ltac:(lia)). lia.
    + exact (step true f k ok h).
    + exact (step false f k ok h).
Qed.

Lemma read_bit s f k z u (e : ink (node s f k) z = ink (node s f k) u) :
    input s f z = input s f u /\ ink (k (input s f z)) z = ink (k (input s f u)) u.
Proof. apply split_bit. destruct s; exact e. Qed.

Lemma rep_preserves s f k gs (h : Intact (node s f k) gs) i :
    f (digit (rep s gs i)) = f (digit i).
Proof.
  revert i. induction gs as [|g gs ih]; intro i. reflexivity.
  assert (tail : Intact (node s f k) gs) by (intros u m; apply h; now right).
  apply (eq_trans (ih tail (merge s i g))).
  destruct g as [|p rest]. reflexivity.
  cbn [merge]. destruct (existsb (fun z => coord s z =? i) (p::rest)) eqn:hit.
  - apply existsb_exists in hit as [w [hw eq]]. apply Nat.eqb_eq in eq. subst i.
    pose proof (h _ (or_introl eq_refl) p (or_introl eq_refl)) as head.
    exact (proj1 (read_bit s f k p w (proj2 head w hw))).
  - reflexivity.
Qed.

Lemma listed s f k gs (h : Intact (node s f k) gs) :
    exists m, In m (menus s gs) /\ Slice (say s m) s f.
Proof.
  set (xs:=nodup Nat.eq_dec (map (rep s gs) axis)).
  set (allowed:=filter (fun i => f (digit i)) xs).
  exists (filter (fun i => existsb (Nat.eqb (rep s gs i)) allowed) axis).
  split.
  - unfold menus. apply in_map_iff. exists allowed. split. reflexivity. apply pick_filter.
  - intros z hz.
    assert (ok : In (coord s z) axis) by (destruct s; [exact (proj1 hz)|exact (proj2 hz)]).
    assert (r : In (rep s gs (coord s z)) xs) by (unfold xs; apply nodup_In,in_map; assumption).
    apply eq_true_iff_eq. unfold input,say. rewrite existsb_exists. split.
    + intros [y [m e]]. apply Nat.eqb_eq in e. subst y. apply filter_In in m as [_ t].
      apply existsb_exists in t as [w [m e]]. apply Nat.eqb_eq in e. subst w.
      apply filter_In in m as [_ t]. rewrite (rep_preserves _ _ _ _ h) in t. exact t.
    + intro yes. exists (coord s z). split. 2:apply Nat.eqb_refl.
      apply filter_In. split. assumption. apply existsb_exists.
      exists (rep s gs (coord s z)). split. 2:apply Nat.eqb_refl.
      apply filter_In. split. assumption. now rewrite (rep_preserves _ _ _ _ h).
Qed.

Lemma intactStep s f k gs (h : Intact (node s f k) gs) q (l : Slice q s f) v :
    Intact (k v) (filter (belongs q v) gs).
Proof.
  intros g mem. apply filter_In in mem as [hit e].
  pose proof (h g hit) as block. destruct g as [|p rest]. discriminate.
  cbn [belongs] in e. rewrite Bool.eqb_true_iff in e.
  pose proof (block p (or_introl eq_refl)) as first.
  rewrite (l _ (proj1 first)) in e.
  intros z mz. pose proof (block z mz) as second. split. exact (proj1 second).
  intros u mu. destruct (read_bit s f k p z (proj2 first _ mz)) as [zz _].
  destruct (read_bit s f k p u (proj2 first _ mu)) as [uu _].
  pose proof (proj2 (read_bit s f k z u (proj2 second _ mu))) as val.
  now rewrite <- zz, <- uu, e in val.
Qed.

Theorem impossible d : forall t x gs, Domain x -> Good t x -> Intact t gs ->
    depth t <= d+3 -> blocked d gs x = true -> False.
Proof.
  induction d as [|d ih]; intros t x gs domain ok h budget cert.
  - pose proof (capacity 2 t x domain ok budget) as small.
    change ((4 <? length x) = true) in cert. apply Nat.ltb_lt in cert.
    change (length x <= 4) in small. lia.
  - cbn [blocked] in cert. apply andb_true_iff in cert as [many all].
    apply Nat.ltb_lt in many.
    assert (step : forall s f k, Good (node s f k) x -> Intact (node s f k) gs ->
         depth (node s f k) <= S d+3 -> False).
    { intros s f k works whole time.
      destruct (listed s f k gs whole) as [m [mem l]].
      set (q:=say s m).
      assert (sameAll : forallb (same q) gs = true).
      { rewrite forallb_forall. intros g mg. pose proof (whole g mg) as group.
        destruct g as [|p rest]. reflexivity.
        cbn [same]. rewrite forallb_forall. intros z mz.
        pose proof (group p (or_introl eq_refl)) as onP.
        unfold q. rewrite (l z (proj1 (group z (or_intror mz)))), (l p (proj1 onP)).
        apply Bool.eqb_true_iff. exact (eq_sym (proj1 (read_bit s f k p z (proj2 onP z (or_intror mz))))). }
      rewrite forallb_forall in all. specialize (all s ltac:(destruct s; simpl; auto)).
      rewrite forallb_forall in all. specialize (all m mem).
      apply orb_true_iff in all as [bad|next].
      - unfold q in sameAll. rewrite sameAll in bad. discriminate.
      - apply existsb_exists in next as [v [_ active]].
        apply (ih (k v) (part q v x) (filter (belongs q v) gs)).
        + now apply domPart.
        + exact (follows _ _ _ _ domain works _ l v).
        + exact (intactStep _ _ _ _ whole _ l v).
        + exact (below s f k (d+3) time v).
        + exact active. }
    destruct t as [v|f k|f k].
    + pose proof (short (leaf v) x domain ok ltac:(cbn [depth];lia)). lia.
    + exact (step true f k ok h budget).
    + exact (step false f k ok h budget).
Qed.
