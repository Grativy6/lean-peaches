From Stdlib Require Import ZArith Lia List.
Require Import Distance27 Fixed27.
Import ListNotations.
Open Scope Z_scope.

Definition pool := [20;21;22;23;24;25;26;27;28;29;30;31;32;33;34].
Definition leftPanel := [22;23;25;26;27;29;31;32;34].
Definition rightPanel := [23;25;26;27;29;31;32;33;34].
Definition legal (p:list Z) := incl p pool.
Definition keep (p d:list Z) := filter (fun m=>negb (existsb (Z.eqb m) d)) p.
Definition survives (q:list Z->Prop) p := forall b u v, q (keep p [b;u;v]).
Definition paid p x b e (f:Z->Z) := forall m,In m p -> m<>b -> m<>e -> f m=shows m x.
Definition decodes p := forall x y b u v f,permitted x->permitted y->
   paid p x b u f->paid p y b v f->x=y.
Definition identifies p := forall x b u v f,permitted x->
   paid p x b u f->paid p truth b v f->x=truth.
Definition covers (p:list Z) := incl leftPanel p \/ incl rightPanel p.

Lemma kept m p d : In m (keep p d) <-> In m p /\ ~In m d.
Proof.
  unfold keep. rewrite filter_In,Bool.negb_true_iff. apply and_iff_compat_l.
  rewrite <-Bool.not_true_iff_false, existsb_exists. split.
  - intros h e. apply h. exists m. now rewrite Z.eqb_refl.
  - intros h [x [a b]]. apply Z.eqb_eq in b. subst;contradiction.
Qed.

Theorem witnesses p x y b u v :
   same (keep p [b;u;v]) x y <-> exists f,paid p x b u f /\ paid p y b v f.
Proof.
  split.
  - intro h. exists (fun m=>if m=?u then shows m y else shows m x).
    split;intros m a ne e.
    + now rewrite (proj2 (Z.eqb_neq _ _) e).
    + destruct (m=?u) eqn:E;[reflexivity|]. apply Z.eqb_neq in E.
      apply h,kept. split;[assumption|cbn;intuition congruence].
  - intros [f [r s]] m H. apply kept in H. destruct H as [p0 d]. cbn in d.
    transitivity (f m);[symmetry;apply r|apply s];intuition congruence.
Qed.

Lemma recover p : decodes p <-> survives all_counts p.
Proof.
  split.
  - intros ok b u v x y hx hy h. apply witnesses in h. destruct h as [f [a c]].
    exact (ok _ _ _ _ _ _ hx hy a c).
  - intros ok x y b u v f hx hy a c. apply (ok b u v x y hx hy),witnesses. now exists f.
Qed.
Lemma recover_actual p : identifies p <-> survives only p.
Proof.
  split.
  - intros ok b u v x hx h. apply witnesses in h. destruct h as [f [a c]].
    exact (ok _ _ _ _ _ hx a c).
  - intros ok x b u v f hx a c. apply (ok b u v x hx),witnesses. now exists f.
Qed.
Lemma implied p : decodes p -> identifies p.
Proof.
  intros h x b u v f hx a r. apply (h x truth b u v f);try assumption.
  unfold permitted,truth;lia.
Qed.

Lemma legal_pool : valid pool.
Proof. intros i h. cbn [In pool] in h. lia. Qed.

Lemma keep_subset p q d : incl p q -> incl (keep p d) (keep q d).
Proof.
  intros h i a. apply kept in a. apply kept. firstorder.
Qed.

Lemma keep_length p d : NoDup p -> (length p<=length (keep p d)+length d)%nat.
Proof.
  intro h. rewrite <-length_app. apply NoDup_incl_length;[exact h|].
  intros i a. apply in_app_iff. destruct (in_dec Z.eq_dec i d) as [b|b].
  - right;exact b.
  - left;now apply kept.
Qed.
