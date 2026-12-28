From Stdlib Require Import List Bool NArith PeanoNat Lia.
Require Import Layouts ThreeMarks PrivateLabels Petals Sunflower .
Import ListNotations.
Open Scope N_scope.



(* Only the labels of a witness outside the common core can disappear. *)
Definition outside (w c:N) := N.lxor w (N.land w c).

Theorem inside_law (w c:N) : subset (outside w c) w=true.
Proof.
  unfold subset. apply N.eqb_eq. apply N.bits_inj. intro i.
  unfold outside. rewrite N.land_spec,!N.lxor_spec,!N.land_spec.
  destruct (N.testbit w i),(N.testbit c i);reflexivity.
Qed.

Theorem split_law (w c:N) : N.lor c (outside w c)=N.lor c w /\ N.land c (outside w c)=0.
Proof.
  unfold outside. split;apply N.bits_inj;intro i.
  - rewrite !N.lor_spec,!N.lxor_spec,!N.land_spec.
    destruct (N.testbit w i),(N.testbit c i);reflexivity.
  - rewrite N.land_spec,N.lxor_spec,N.land_spec.
    destruct (N.testbit w i),(N.testbit c i);reflexivity.
Qed.

Theorem inherit_law (w c x y:N) (p:subset c x=true) (q:subset c y=true)
    (e:N.land x (outside w c)=N.land y (outside w c)) : N.land x w=N.land y w.
Proof.
  apply N.bits_inj. intro i.
  pose proof (bit_law _ _ i p) as a. pose proof (bit_law _ _ i q) as b.
  apply (f_equal (fun d=>N.testbit d i)) in e. cbv beta in e.
  unfold outside in e. rewrite !N.land_spec,!N.lxor_spec,!N.land_spec in e.
  rewrite !N.land_spec.
  destruct (N.testbit c i),(N.testbit w i),(N.testbit x i),(N.testbit y i);
    cbn in *;intuition congruence.
Qed.

Theorem stay_law (xs:list N) (many:(2<=length xs)%nat) (c:N)
    (common:forall x,In x xs -> subset c x=true) (ys:list N) (d:In ys (drops xs)) :
    subset c (pool ys)=true.
Proof.
  pose proof (PrivateLabels.sub_law xs ys d) as sub.
  assert (nonempty:ys<>nil).
  { destruct xs as [|a rest]. cbn in many. lia.
    destruct d as [e|p].
    - intros g. rewrite e,g in many. cbn in many. lia.
    - apply in_map_iff in p. destruct p as [z [eq _]]. subst ys. discriminate. }
  destruct ys as [|t ts]. contradiction.
  exact (trans_law _ _ _ (common t (sub t (or_introl eq_refl))) (left_law _ _)).
Qed.

Theorem cover_law (xs:list N) (c w:N)
    (small:pool xs<2048) (many:(2<=length xs)%nat)
    (cost:weight (pool xs)=(length xs+4)%nat) (size:weight c=4%nat)
    (common:forall x,In x xs -> subset c x=true)
    (cw:subset c (pool xs)=true) (ww:subset w (pool xs)=true)
    (needed:Matters w xs) : N.lor c w=pool xs.
Proof.
  pose proof (trans_law _ _ _ (inside_law w c) ww) as own.
  assert (privateOnly:Matters (outside w c) xs).
  { intros ys i e. exact (needed _ i (inherit_law w c _ _ (stay_law xs many c common ys i) cw e)). }
  pose proof (PrivateLabels.count_law _ _ (N.le_lt_trans _ _ _ (shrink_law _ _ own) small) privateOnly) as k.
  rewrite (full_law _ _ own) in k.
  pose proof (cardinal_law c (outside w c)) as t.
  destruct (PrivatePart.split_law w c) as [u v].
  assert (h:weight 0=0%nat) by reflexivity. rewrite u,v,h,size in t.
  exact (equal_law _ _ small (PrivateLabels.union_law _ _ _ cw ww) (ltac:(lia))).
Qed.
