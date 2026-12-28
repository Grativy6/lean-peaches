From Stdlib Require Import List Bool NArith Lia PeanoNat.
Require Import Layouts ThreeMarks.
Import ListNotations.
Open Scope N_scope.



(* A shared event is retained once, irrespective of how many rows supply it. *)
Fixpoint pool (xs:list N) : N :=
  match xs with nil=>0 | x::rest=>N.lor x (pool rest) end.

Fixpoint drops (xs:list N) : list (list N) :=
  match xs with nil=>nil | x::rest=>rest::map (cons x) (drops rest) end.

Definition Bounded (xs:list N) := forall x,In x xs -> x<2048.
Definition view (k:N) (xs:list N) := N.land (pool xs) k.
Definition Matters (k:N) (xs:list N) := forall ys,In ys (drops xs) -> view k ys <> view k xs.

Theorem bounded_law (xs:list N) (ok:Bounded xs) : pool xs<2048.
Proof.
  induction xs as [|x xs ih]. cbn. reflexivity.
  exact (cap_law _ _ (ok x (or_introl eq_refl)) (ih (fun t h=>ok t (or_intror h)))).
Qed.

Theorem append_law (xs ys:list N) : pool (xs++ys)=N.lor (pool xs) (pool ys).
Proof.
  induction xs as [|a xs ih].
  - reflexivity.
  - cbn [app pool]. rewrite ih,N.lor_assoc. reflexivity.
Qed.

Theorem row_law (x:N) (xs:list N) (h:In x xs) : subset x (pool xs)=true.
Proof.
  induction xs as [|y ys ih]. contradiction.
  destruct h as [e|t].
  - subst y. exact (left_law _ _).
  - exact (trans_law _ _ _ (ih t) (right_law y _)).
Qed.

Theorem union_law (u v k:N) (h:subset u k=true) (j:subset v k=true) :
    subset (N.lor u v) k=true.
Proof.
  unfold subset in *. apply N.eqb_eq in h,j. apply N.eqb_eq.
  rewrite N.land_lor_distr_l,h,j. reflexivity.
Qed.

Theorem monotone_law (xs ys:list N) (h:forall t,In t xs->In t ys) :
    subset (pool xs) (pool ys)=true.
Proof.
  induction xs as [|x xs ih]. reflexivity.
  exact (union_law _ _ _ (row_law x ys (h x (or_introl eq_refl))) (ih (fun t i=>h t (or_intror i)))).
Qed.

Theorem drop_law (xs:list N) (t:N) (h:In t xs) :
    exists ys, In ys (drops xs) /\ forall x,In x xs -> x<>t -> In x ys.
Proof.
  induction xs as [|z zs ih]. contradiction.
  destruct h as [e|i].
  - subst z. exists zs. split. left. reflexivity.
    intros x [u|v] k. congruence. exact v.
  - destruct (ih i) as [ys [m r]]. exists (z::ys). split.
    + right. exact (in_map (cons z) _ _ m).
    + intros x [u|v] k. left. exact u. right. exact (r x v k).
Qed.

Theorem sub_law (xs ys:list N) (h:In ys (drops xs)) : forall t,In t ys -> In t xs.
Proof.
  revert ys h. induction xs as [|x xs ih];intros ys h. contradiction.
  destruct h as [e|m].
  - subst ys. intros t j. right. exact j.
  - apply in_map_iff in m. destruct m as [r [g k]]. subst ys.
    intros t [u|v]. left. exact u. right. exact (ih r k t v).
Qed.

Theorem tail_law (k x:N) (xs:list N) (h:Matters k (x::xs)) : Matters k xs.
Proof.
  intros ys mem eq. apply (h (x::ys)). right. exact (in_map (cons x) _ _ mem).
  unfold view in *. cbn [pool]. rewrite !N.land_lor_distr_l,eq. reflexivity.
Qed.

Theorem step_law (k x:N) (xs:list N) (small:k<2048) (h:Matters k (x::xs)) :
    (weight (view k xs) < weight (view k (x::xs)))%nat.
Proof.
  apply grow_law.
  - apply (N.le_lt_trans _ k _ (N.land_le_r _ _) small).
  - apply (N.le_lt_trans _ k _ (N.land_le_r _ _) small).
  - unfold view. cbn [pool]. rewrite N.land_lor_distr_l. apply right_law.
  - exact (h xs (or_introl eq_refl)).
Qed.

Theorem count_law (k:N) (xs:list N) (small:k<2048) (h:Matters k xs) :
    (length xs<=weight (view k xs))%nat.
Proof.
  induction xs as [|x xs ih]. cbn. lia.
  pose proof (step_law k x xs small h) as u.
  specialize (ih (tail_law _ _ _ h)). cbn [length]. lia.
Qed.

Theorem price_law (k:N) (d:nat) (xs:list N) (small:k<2048) (h:Matters k xs)
    (pos:xs<>nil) (width:forall x,In x xs -> (d<=weight (N.land x k))%nat) :
    (length xs+d<=weight (view k xs)+1)%nat.
Proof.
  induction xs as [|x xs ih]. contradiction.
  destruct xs as [|v vs].
  - pose proof (width x (or_introl eq_refl)) as z.
    unfold view. cbn [length pool]. rewrite N.lor_0_r. lia.
  - pose proof (step_law _ _ _ small h).
    specialize (ih (tail_law _ _ _ h) (ltac:(discriminate)) (fun y u=>width y (or_intror u))).
    cbn [length] in *. lia.
Qed.

Theorem full_law (k:N) (xs:list N) (s:subset k (pool xs)=true) : view k xs=k.
Proof. unfold subset in s. unfold view. rewrite N.land_comm. exact (proj1 (N.eqb_eq _ _) s). Qed.

Theorem row_view_law (x:N) (xs:list N) (h:In x xs) : N.land x (pool xs)=x.
Proof. exact (proj1 (N.eqb_eq _ _) (row_law x xs h)). Qed.
