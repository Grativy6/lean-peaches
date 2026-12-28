(* The size estimate used by CountWords. Only the existence of a real
   quadratic profile is required. It accounts for half as many labels. *)
From Stdlib Require Import Reals Psatz List Arith ZArith.
Require Import IntegerForms Canonical53 Partners ProductWords QuadraticFrame
  ComplexPairs Evaluate53 Interpolation53 SizeBins.
Require RatioCodes FiniteBoxes WordRows.
Import ListNotations.
Open Scope R_scope.

Definition question p b q := bin b (size (value p (upperRoot q))).
Definition list_at qs p b := map (question p b) qs.

Lemma same_map (A B:Type) (f g:A->B) xs (h:map f xs=map g xs) :
    forall x,In x xs -> f x=g x.
Proof.
  induction xs as [|a xs ih];[intros x []|].
  cbn in h. injection h as e endlist. intros x [<-|m];[assumption|now apply ih].
Qed.

Lemma at_most qs b x y
    (hx:forall z,In z (expand qs)->enclosed b (size (value x z)))
    (hy:forall z,In z (expand qs)->enclosed b (size (value y z)))
    (eq:list_at qs x b=list_at qs y b) z (m:In z (expand qs)) :
    size (value x z)<=2*size (value y z).
Proof.
  apply in_flat_map in m. destruct m as [q [u s]].
  assert (present:In (upperRoot q) (expand qs)).
  { apply in_flat_map. exists q. split;[assumption|now left]. }
  pose proof (same_map _ _ _ _ _ eq q u) as tag.
  pose proof (bin_close _ _ _ (hx _ present) (hy _ present) tag) as close.
  destruct s as [<-|[<-|[]]];[exact close|now rewrite !size_star].
Qed.

Lemma factor_bound f z p t v d (width:(0<length f)%nat) (root:value (mon f) z=real 0)
    (paid:pair f t v d) (h:size (value p z)<=2*size (value t z)) :
    size (value (red f (mulp p v)) z)<=2*(IZR (2^d))^2.
Proof.
  rewrite (at_root _ _ width root),mul_at,prod_size.
  rewrite <-(view _ _ width root _ _ _ paid),<-Rmult_assoc.
  now apply Rmult_le_compat_r;[apply pos_size|].
Qed.

Lemma rounded K (pos:0<=K) : exists u:Z,(0<=u)%Z /\ 2*K<=(IZR u)^2.
Proof.
  exists (up (2*K+1)). pose proof (proj1 (archimed (2*K+1))). split.
  - apply le_IZR. change (0<=IZR (up (2*K+1))). lra.
  - nra.
Qed.

Theorem estimate f r n (len:length f=(2*r)%nat) (pos:(0<length f)%nat)
    (enough:profile (mon f) r) : RatioCodes.arch_bound f n r.
Proof.
  intros p family. destruct enough as [qs [length0 [nd good]]].
  set (zs:=expand qs).
  assert (l:length zs=length f) by (unfold zs;now rewrite number,len,length0).
  assert (roots0:forall z,In z zs->value (mon f) z=real 0) by (intros;now apply (roots _ qs)).
  destruct (uniform _ zs _ _ pos family roots0) as [b cost].
  destruct (interpolate _ (distinct _ _ good nd)) as [K [posK lower]].
  destruct (rounded _ posK) as [u [positive large]].
  exists (2*b+1)%nat,u. split;[assumption|].
  intros m big. exists (fun x=>list_at qs (input p n x) (b*m)).
  split.
  - intros x small. unfold FiniteBoxes.within,list_at. split;[now rewrite length_map|].
    intros j h. apply in_map_iff in h. destruct h as [q [<- w]].
    assert (present:In (upperRoot q) zs).
    { apply in_flat_map. exists q. split;[assumption|now left]. }
    pose proof (proj1 (bin_ok _ _ (cost _ _ small _ present))). unfold question;nia.
  - intros x y a c same v d paid.
    pose proof (at_most _ _ _ _ (cost _ _ a) (cost _ _ c) same) as h.
    set (q:=red f (mulp (input p n x) v)).
    assert (dim:length (map ofZ q)=length zs) by (unfold q;rewrite length_map,l;apply length_red,pos).
    set (w:=IZR (2^d)).
    assert (posW:0<w) by (unfold w;change (IZR 0<IZR (2^d));apply IZR_lt,Z.pow_pos_nonneg;[lia|apply paid]).
    assert (all:forall z,In z zs->size (eval (map ofZ q) z)<=2*w^2).
    { intros z mem. exact (factor_bound _ _ _ _ _ _ pos (roots0 _ mem) paid (h _ mem)). }
    intros i mem. assert (inZ:In (ofZ i) (map ofZ q)) by (apply in_map;exact mem).
    pose proof (lower _ (2*w^2) dim ltac:(nra) all _ inZ) as lim.
    unfold ofZ in lim. rewrite real_size in lim.
    apply le_IZR. rewrite mult_IZR,<-Rabs_Zabs. fold w.
    pose proof (IZR_le _ _ positive) as U. change (0<=IZR u) in U.
    pose proof (Rmult_le_compat_r (w^2) _ _ ltac:(nra) large) as comp.
    assert (coarse:(IZR i)^2 <= (IZR u*w)^2) by nra.
    assert (sign:0<=IZR u*w) by nra.
    apply Rabs_le. generalize dependent (IZR u*w). intros a0 h1 h2. nra.
Qed.
