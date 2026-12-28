From Stdlib Require Import ZArith Reals Lra Lia.
Require Import Lattice CommonCell SamePoint MotionArc Glide Walls OneMotion WallCount.
Open Scope R_scope.
Local Abbreviation K := R.



Definition Hits (f g:K->K) (n:Z) (t:K) :=
  0<t /\ t<1 /\ ((slotX n /\ f t=wall (xCut n)) \/ (slotY n /\ g t=wall (yCut n))).

Definition Event (t:K) := 0<t /\ t<1 /\ exists i:Z, posX t=wall i \/ posY t=wall i.

Theorem x_range_law (i:Z) : xInside i <-> posX 0<wall i /\ wall i<posX 1.
Proof.
  assert (a:xInside i <-> 2000000*16389537 < IZR i*19418 /\ IZR i*239698092 < 2000000*202579217873).
  { unfold xInside,bothI,below. split;intros [h g];split.
    - apply IZR_lt in h. rewrite !mult_IZR in h. exact h.
    - apply IZR_lt in g. rewrite !mult_IZR in g. exact g.
    - apply lt_IZR. rewrite !mult_IZR. exact h.
    - apply lt_IZR. rewrite !mult_IZR. exact g. }
  rewrite a. unfold posX,numerX,denom,wall. split;intros [h g];split;lra.
Qed.

Theorem y_range_law (i:Z) : yInside i <-> posY 0<wall i /\ wall i<posY 1.
Proof.
  assert (a:yInside i <-> 2000000*(-8409999) < IZR i*97090 /\ IZR i*239698092 < 2000000*(-20654479409)).
  { unfold yInside,bothI,below. split;intros [h g];split.
    - apply IZR_lt in h. rewrite !mult_IZR in h. exact h.
    - apply IZR_lt in g. rewrite !mult_IZR in g. exact g.
    - apply lt_IZR. rewrite !mult_IZR. exact h.
    - apply lt_IZR. rewrite !mult_IZR. exact g. }
  rewrite a. unfold posY,numerY,denom,wall. split;intros [h g];split;lra.
Qed.

Theorem no_vertex_law (i j:Z) (t:K) (lo:0<=t) (hi:t<=1)
    (x:posX t=wall i) (y:posY t=wall j) : False.
Proof.
  pose proof (interior_law _ lo hi) as p. rewrite x,y in p.
  destruct (range_law _ _ i j p (ltac:(lra)) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))) as [_ q].
  pose proof (parent_law _ lo hi) as e. rewrite x,y in e. destruct q;lra.
Qed.

Theorem hit_law (n:Z) (h:available n) : exists t:K, Hits posX posY n t.
Proof.
  destruct (proj1 (split_law n) h) as [a|b].
  - destruct (proj1 (x_range_law _) (proj1 (x_forward _ a))) as [l r].
    destruct (meeting_law 0 1 (wall (xCut n)) posX trueX (proj1 continuous_law)
      (fun t p q => proj1 (source_law t p q)) (Rle_refl _) Rlt_0_1 (Rle_refl _) l r) as [t [lo [hi eq]]].
    exists t. exact (conj lo (conj hi (or_introl (conj a eq)))).
  - destruct (proj1 (y_range_law _) (proj1 (y_forward _ b))) as [l r].
    destruct (meeting_law 0 1 (wall (yCut n)) posY trueY (proj1 (proj2 continuous_law))
      (fun t p q => proj2 (source_law t p q)) (Rle_refl _) Rlt_0_1 (Rle_refl _) l r) as [t [lo [hi eq]]].
    exists t. exact (conj lo (conj hi (or_intror (conj b eq)))).
Qed.

Theorem unique_time_law (n:Z) (s t:K) (a:Hits posX posY n s) (b:Hits posX posY n t) : s=t.
Proof.
  destruct a as [lo [hi w]]. destruct b as [p [q v]].
  assert (eq:posX s=posX t \/ posY s=posY t).
  { destruct w as [[i h]|[i h]];destruct v as [[j g]|[j g]].
    - left;congruence.
    - exfalso. exact (disjoint_law n i j).
    - exfalso. exact (disjoint_law n j i).
    - right;congruence. }
  destruct (total_order_T s t) as [[h|h]|h].
  - pose proof (progress_law _ _ (Rlt_le _ _ lo) h (Rlt_le _ _ q)). destruct eq;lra.
  - exact h.
  - pose proof (progress_law _ _ (Rlt_le _ _ p) h (Rlt_le _ _ hi)). destruct eq;lra.
Qed.

Theorem index_law (t:K) (e:Event t) : exists n:Z, available n /\ Hits posX posY n t.
Proof.
  destruct e as [a [b [i h]]].
  destruct (progress_law _ _ (Rle_refl _) a (Rlt_le _ _ b)) as [p q].
  destruct (progress_law _ _ (Rlt_le _ _ a) b (Rle_refl _)) as [r s].
  destruct h as [x|y].
  - destruct (x_backward i (proj2 (x_range_law i) (ltac:(split;lra)))) as [j k].
    exists (xRank i). split. apply split_law. auto.
    split. exact a. split. exact b. left. split. exact j. rewrite k. exact x.
  - destruct (y_backward i (proj2 (y_range_law i) (ltac:(split;lra)))) as [j k].
    exists (yRank i). split. apply split_law. auto.
    split. exact a. split. exact b. right. split. exact j. rewrite k. exact y.
Qed.

Theorem unique_index_law (t:K) (n m:Z) (a:Hits posX posY n t) (b:Hits posX posY m t) : n=m.
Proof.
  destruct a as [l [r u]].
  assert (one:forall i j:Z, wall i=wall j -> i=j).
  { intros i j eq. unfold wall in eq. apply eq_IZR. lra. }
  destruct u as [[_ p]|[_ p]];destruct (proj2 (proj2 b)) as [[_ q]|[_ q]].
  - assert (z:=one _ _ (eq_trans (eq_sym p) q)). unfold xCut in z. lia.
  - exfalso. exact (no_vertex_law _ _ t (Rlt_le _ _ l) (Rlt_le _ _ r) p q).
  - exfalso. exact (no_vertex_law _ _ t (Rlt_le _ _ l) (Rlt_le _ _ r) q p).
  - assert (z:=one _ _ (eq_trans (eq_sym p) q)). unfold yCut in z. lia.
Qed.

Theorem transport_law (f g:K->K) (walk:Trace f g) (n:Z) (t:K) :
    Hits posX posY n t <-> Hits f g n t.
Proof.
  assert (p:0<t -> t<1 -> forall i:Z, (posX t=wall i <-> f t=wall i) /\ (posY t=wall i <-> g t=wall i)).
  { intros lo hi. exact (proj1 (proj2 (proj2 (proj2 (records_law _ _ walk t (Rlt_le _ _ lo) (Rlt_le _ _ hi)))))). }
  split;intros [l [h w]];split;[exact l| |exact l| ];try (split;[exact h|]).
  - rewrite (proj1 (p l h (xCut n))),(proj2 (p l h (yCut n))) in w. exact w.
  - rewrite (proj1 (p l h (xCut n))),(proj2 (p l h (yCut n))). exact w.
Qed.

Theorem count_law :
    total=3113560%Z /\
    (forall n:Z, available n -> exists! t:K, Hits posX posY n t) /\
    (forall t:K, Event t -> exists! n:Z, available n /\ Hits posX posY n t) /\
    exists f g:K->K, Trace f g /\ forall n t, Hits posX posY n t <-> Hits f g n t.
Proof.
  split. reflexivity.
  split. intros n h. destruct (hit_law n h) as [t w].
  exists t. split. exact w. intros s u. exact (unique_time_law n t s w u).
  split. intros t e. destruct (index_law t e) as [n [u w]].
  exists n. split. exact (conj u w). intros m h. exact (unique_index_law t n m w (proj2 h)).
  destruct trace_law as [f [g h]]. exists f,g. exact (conj h (transport_law f g h)).
Qed.
