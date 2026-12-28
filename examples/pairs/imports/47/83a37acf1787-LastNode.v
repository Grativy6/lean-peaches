(* One missing value in a monic divided difference.
   Retain one parity bit of the leading coefficient throughout. *)
From Stdlib Require Import Arith ZArith Lia List Sorting.Permutation.
Require Import PolynomialRows SplitRows MeterForm.
Import ListNotations.
Local Open Scope Z_scope.
Definition deep d x := (bits d|x).
Definition report d x a := exists z,x=bits d*(a+2*z).
Definition high (f:Z->Z) xs y :=
    forall i, In i xs -> deep (S (cost i (y::xs))) (f i).

Lemma self x : depth (x-x)=O.
Proof. rewrite Z.sub_diag;reflexivity. Qed.
Lemma reverse x y : depth (x-y)=depth (y-x).
Proof. replace (x-y) with (-(y-x)) by ring;destruct (y-x);reflexivity. Qed.
Lemma cancel d z a u b (mult:report d ((2*u+1)*z) ((2*u+1)*a-b)) :
    report d z (a-b).
Proof.
  assert (dv:deep (S d) (z-bits d*(a-b))).
  { unfold deep;apply (discard _ u).
    destruct mult as [t e];exists (t+u*b). rewrite twice.
    replace ((2*u+1)*(z-bits d*(a-b))) with
      ((2*u+1)*z-(2*u+1)*bits d*(a-b)) by ring. rewrite e;ring. }
  destruct dv as [t e];exists t;rewrite twice in e;nia.
Qed.
Lemma pay d z a (r:report d z a) : deep d z.
Proof. destruct r as [t ->]. apply Z.divide_factor_l. Qed.
Lemma odd d z (r:report d z 1) : ~deep (S d) z.
Proof.
  destruct r as [u e]. intros [q bad]. rewrite twice in bad.
  assert (1+2*u=2*q) by (apply (proj1 (Z.mul_cancel_l _ _ (bits d) (nonzero _)));nia).
  lia.
Qed.
Lemma strip_paid d x z (nz:x<>0) (h:deep (depth x+d) (x*z)) : deep d z.
Proof. exact (strip x z d (depth x+d) nz ltac:(lia) h). Qed.

(* To remove x from a k+1 point test, subtract a multiple of the
   product over all other points. Its leading term carries the price.
   The new polynomial vanishes at x, so it can be divided by X-x. *)
Lemma remove_known xs x y f a b
    (formF:form (S (length xs)) a f)
    (fresh:~In x (y::xs)) (sample:f x=bits (cost x (y::xs))*b)
    (rest:forall i,In i xs -> deep (S (cost i (y::x::xs))) (f i)) :
    exists u g,form (length xs) ((2*u+1)*a-b) g /\
       high g xs y /\ (2*u+1)*f y=(y-x)*g y.
Proof.
  destruct (prod_exact x (y::xs) fresh) as [u product_eq].
  pose proof (combine _ _ _ _ _ (2*u+1) (-b) formF (prod_form (y::xs))) as h.
  replace ((2*u+1)*a+ -b*1) with ((2*u+1)*a-b) in h by ring.
  destruct (h x) as [g [p eq]]. exists u,g;split;[exact p|].
  assert (key:forall z,In z (y::xs) -> (2*u+1)*f z=(z-x)*g z).
  { intros z mem. specialize (eq z).
    rewrite product_eq,sample,(prod_zero _ _ mem) in eq.
    rewrite <-eq;ring. }
  split;[|apply key;left;reflexivity].
  intros i mem. assert (diff:i-x<>0) by (intro e;apply fresh;right;replace x with i by lia;exact mem).
  apply (strip_paid _ (i-x) _ diff).
  rewrite <- (key i (or_intror mem)). unfold deep;apply Z.divide_mul_r.
  specialize (rest i mem). cbn [cost] in *.
  replace (depth (i-x)+S (depth (i-y)+cost i xs))%nat with
     (S (depth (i-y)+(depth (i-x)+cost i xs))) by lia;exact rest.
Qed.

Lemma read_back xs x y f a b u g (diff:y<>x)
   (eq:(2*u+1)*f y=(y-x)*g y)
   (rest:report (cost y xs) (g y) ((2*u+1)*a-b)) :
   report (cost y (x::xs)) (f y) (a-b).
Proof.
  apply (cancel _ _ _ u). rewrite eq.
  destruct (extract (y-x) ltac:(lia)) as [v t],rest as [m h].
  exists (m+v*((2*u+1)*a-b+2*m)).
  cbn [cost];rewrite concat,h;rewrite t at 1;ring.
Qed.

Theorem forced xs y f a (nd:NoDup (y::xs)) (formF:form (length xs) a f)
    (paid:high f xs y) : report (cost y xs) (f y) a.
Proof.
  revert f a nd formF paid. induction xs as [|x xs ih];intros f a nd formF paid.
  - exists 0;rewrite formF;change (a=1*(a+2*0));ring.
  - inversion nd as [|? ? ny ndx];subst. inversion ndx as [|? ? nx clean];subst.
    cbn [In] in ny. assert (fresh:~In x (y::xs)) by (cbn;intuition congruence).
    destruct (paid x ltac:(left;reflexivity)) as [w e].
    rewrite twice in e. cbn [cost] in e;rewrite self,Nat.add_0_l in e.
    assert (sample:f x=bits (cost x (y::xs))*(2*w)) by (cbn [cost];nia).
    destruct (remove_known xs x y f a (2*w) formF fresh sample
      (fun i h=>paid i (or_intror h))) as [u [g [hg [pass ey]]]].
    assert (new:NoDup (y::xs)) by (constructor;tauto).
    destruct (read_back xs x y f a _ u g ltac:(intuition congruence) ey
      (ih g _ new hg pass)) as [v eq].
    exists (v-w);rewrite eq;ring.
Qed.

Theorem swivel xs x y f a b (nd:NoDup (y::x::xs))
    (formF:form (S (length xs)) a f)
    (sample:f x=bits (cost x (y::xs))*b)
    (rest:forall i,In i xs -> deep (S (cost i (y::x::xs))) (f i)) :
    report (cost y (x::xs)) (f y) (a-b).
Proof.
  inversion nd as [|? ? ny ndx];subst. inversion ndx as [|? ? nx clean];subst.
  cbn [In] in ny. assert (fresh:~In x (y::xs)) by (cbn;intuition congruence).
  destruct (remove_known xs x y f a b formF fresh sample rest) as [u [g [hg [pass ey]]]].
  exact (read_back xs x y f a b u g ltac:(intuition congruence) ey
    (forced xs y _ _ ltac:(constructor;tauto) hg pass)).
Qed.

Lemma scale d f a u (shape:form d a f) : form d (u*a) (fun x=>u*f x).
Proof.
  revert f shape;induction d;intros f shape.
  - intro x;now rewrite shape.
  - intro t;destruct (shape t) as [g [G e]].
    exists (fun x=>u*g x);split;[apply IHd;assumption|].
    intro x;rewrite <-Z.mul_sub_distr_l,e;ring.
Qed.

Lemma falls b c z (e:(b<=c)%nat) (h:deep c z) : deep b z.
Proof. exact (lower _ _ _ e h). Qed.
Lemma down_scale d r z (h:deep (r+d) (bits r*z)) : deep d z.
Proof.
  unfold deep in *;rewrite concat in h.
  now apply Z.mul_divide_cancel_l in h;[|apply nonzero].
Qed.
Lemma add_scale d r z (h:deep d z) : deep (r+d) (bits r*z).
Proof. unfold deep;rewrite concat;now apply Z.mul_divide_mono_l. Qed.
Lemma high_both d x y (a:deep d x) (b:deep d y) : deep d (x-y).
Proof. now apply Z.divide_sub_r. Qed.
Lemma exact_depth x t z (eq:x=bits t*(2*z+1)) : depth x=t.
Proof.
  assert (above:~deep (S t) x) by (apply odd;exists z;nia).
  destruct (far _ _ above) as [nz cap].
  destruct (extract x nz) as [u h].
  assert (below:~deep (S (depth x)) x) by (apply odd;exists u;nia).
  destruct (le_lt_dec t (depth x));[lia|exfalso].
  apply below;apply (falls _ t);[lia|rewrite eq;apply Z.divide_factor_l].
Qed.
Lemma native x : deep (depth x) x.
Proof.
  destruct (Z.eq_dec x 0) as [->|nz];[apply Z.divide_0_r|].
  destruct (extract x nz) as [u h];exists (2*u+1);rewrite h at 1;ring.
Qed.
Lemma test_depth x q (nz:x<>0) : deep q x <-> (q<=depth x)%nat.
Proof.
  split.
  - intro pass;destruct (le_lt_dec q (depth x));[assumption|].
    destruct (extract x nz) as [u h]. exfalso.
    apply (odd (depth x) x ltac:(exists u;nia)).
    exact (falls (S (depth x)) q x ltac:(lia) pass).
  - intro le;exact (falls _ _ _ le (native x)).
Qed.
