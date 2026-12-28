(* One dyadic bin per conjugate pair. Choose a common enclosure for
   the generators and widen it in proportion to the exponent limit. *)
From Stdlib Require Import Reals Psatz List Arith ZArith.
Require Import IntegerForms Canonical53 Partners ProductWords QuadraticFrame ComplexPairs Evaluate53.
Import ListNotations.
Open Scope R_scope.

Definition enclosed b x := 1<=2^b*x /\ x<=2^b.

Lemma tall (x:R) : exists n:nat, x<INR n.
Proof.
  exists (Z.to_nat (up x)). rewrite INR_IZR_INZ.
  eapply Rlt_le_trans;[exact (proj1 (archimed x))|apply IZR_le;lia].
Qed.
Lemma enough n : INR n<=2^n.
Proof.
  induction n as [|n ih];[cbn;lra|].
  rewrite S_INR. change (INR n+1<=2*2^n).
  assert (one:1<=2^n).
  { replace 1 with ((1:R)^n) by (apply pow1). apply pow_incr;lra. }
  lra.
Qed.
Lemma widen n m x (p:enclosed n x) (l:(n<=m)%nat) : enclosed m x.
Proof.
  destruct p as [lo hi]. assert (pos:0<=x) by (pose proof (pow_lt 2 n ltac:(lra));nra).
  assert (up:2^n<=2^m).
  { induction l;[lra|]. change (2^n<=2*2^m). pose proof (pow_lt 2 m ltac:(lra));lra. }
  split;nra.
Qed.

Lemma initial x (pos:0<x) : exists n,enclosed n x.
Proof.
  destruct (tall (Rmax x (/x))) as [n big]. exists n.
  pose proof (enough n) as top.
  pose proof (Rmax_l x (/x)). pose proof (Rmax_r x (/x)).
  assert (a:/x<=2^n) by lra.
  pose proof (Rmult_le_compat_r _ _ _ (Rlt_le _ _ pos) a). rewrite Rinv_l in H1 by lra.
  split;lra.
Qed.
Lemma combine n x m y (a:enclosed n x) (b:enclosed m y) (px:0<=x) (py:0<=y) :
    enclosed (n+m) (x*y).
Proof.
  destruct a as [l h]. destruct b as [p q]. unfold enclosed;rewrite pow_add.
  split.
  - replace (2^n*2^m*(x*y)) with (2^n*x*(2^m*y)) by ring. nra.
  - apply Rmult_le_compat;assumption.
Qed.
Lemma power_box n x (h:enclosed n x) (pos:0<=x) k : enclosed (n*k) (x^k).
Proof.
  induction k as [|k ih].
  - rewrite Nat.mul_0_r. unfold enclosed;cbn;lra.
  - replace (n*S k)%nat with (n+n*k)%nat by lia.
    exact (combine n x _ _ h ih pos (pow_le _ _ pos)).
Qed.

Lemma one_place f z n p (pos:(0<length f)%nat) (good:family f n p)
    (root:value (mon f) z=real 0) :
    exists b:nat,forall m x, fits n m x ->
        enclosed (b*m) (size (value (input p n x) z)).
Proof.
  induction n as [|n ih].
  - exists O. intros m x _. cbn [input]. rewrite at_const. unfold ofZ. rewrite real_size.
    unfold enclosed;cbn;lra.
  - destruct (ih ltac:(intros j a;apply good;lia)) as [b prev].
    destruct (good n ltac:(lia)) as [v [d h]].
    destruct (initial _ (live _ _ pos root _ _ _ h)) as [c lo].
    exists (b+c)%nat. intros m x small. cbn [input].
    rewrite mul_at,prod_size,power_at,Nat.mul_add_distr_r.
    apply combine;[apply prev;now apply before| |apply pos_size|apply pow_le,pos_size].
    pose proof (small n ltac:(lia)) as l.
    apply (widen (c*Z.to_nat (x n))%nat);[apply power_box;[exact lo|apply pos_size]|nia].
Qed.

Lemma uniform f zs n p (pos:(0<length f)%nat) (good:family f n p)
    (roots:forall z, In z zs -> value (mon f) z=real 0) :
    exists b:nat,forall m x, fits n m x ->
        forall z, In z zs -> enclosed (b*m) (size (value (input p n x) z)).
Proof.
  induction zs as [|z zs ih].
  - exists O;intros m x h t [].
  - destruct (ih ltac:(intros y t;apply roots;now right)) as [b prev].
    destruct (one_place _ z _ _ pos good (roots _ (in_eq _ _))) as [c price].
    exists (b+c)%nat. intros m x ok y [<-|main].
    + apply (widen (c*m)%nat);[exact (price _ _ ok)|nia].
    + apply (widen (b*m)%nat);[exact (prev _ _ ok _ main)|nia].
Qed.

Fixpoint slot n (x:R) : nat :=
  match n with
  | O=>O
  | S k=>if Rle_dec x (2^k) then slot k x else S k
  end.

Lemma fits_bin n x (bounds:1<=x<=2^n) :
    (slot n x<=n)%nat /\ x<=2^slot n x<=2*x.
Proof.
  induction n as [|n ih].
  - cbn in *;split;[lia|lra].
  - cbn [slot]. destruct (Rle_dec x (2^n)) as [small|large].
    + specialize (ih ltac:(lra)). split;[lia|tauto].
    + split;[lia|]. change (1<=x<=2*2^n) in bounds. change (x<=2*2^n<=2*x). lra.
Qed.

Definition bin b x := slot (b+b) (2^b*x).
Lemma bin_ok b x (h:enclosed b x) :
  (bin b x<=b+b)%nat /\ 2^b*x<=2^bin b x<=2*(2^b*x).
Proof.
  unfold bin. apply fits_bin. rewrite pow_add. split;[apply h|].
  apply Rmult_le_compat_l;[apply pow_le;lra|apply h].
Qed.
Lemma bin_close b x y (a:enclosed b x) (d:enclosed b y) (eq:bin b x=bin b y) :
    x<=2*y.
Proof.
  pose proof (bin_ok _ _ a) as s. pose proof (bin_ok _ _ d) as t.
  rewrite eq in s. apply (Rmult_le_reg_l (2^b));[apply pow_lt;lra|].
  rewrite (Rmult_comm 2 y),<-Rmult_assoc. lra.
Qed.
