From Stdlib Require Import Arith ZArith Lia Bool.
Require Import SixBinary.
Open Scope Z_scope.
Definition half (x:Z) := g x / 2.

Lemma paired x : exists r,x*(x-1)=2*r.
Proof.
  pose proof (Z.div_mod x 2 ltac:(lia)).
  pose proof (Z.mod_pos_bound x 2 ltac:(lia)).
  destruct (Z.eq_dec (x mod 2) 0).
  - exists (x/2*(x-1)). nia.
  - exists (x*(x/2)). replace (x-1) with (2*(x/2)) by lia. ring.
Qed.

Lemma integral x : g x=2*half x.
Proof.
  destruct (paired x) as [u e].
  assert (q:g x=(4*u^3+x+2)*2) by (unfold g;rewrite e;ring).
  unfold half. rewrite q,Z.div_mul by lia. ring.
Qed.

Lemma difference x y : exists k,half x-half y=(x-y)*(1+2*k).
Proof.
  destruct (paired x) as [u a], (paired y) as [v b].
  exists ((x+y-1)*(u^2+u*v+v^2)).
  assert (e:(x-y)*(x+y-1)=2*u-2*v) by (rewrite <-a,<-b;ring).
  apply Z.mul_reg_l with (p:=2);[lia|].
  rewrite Z.mul_sub_distr_l,<-integral,<-integral. unfold g. rewrite a,b.
  replace (2*((x-y)*(1+2*((x+y-1)*(u^2+u*v+v^2))))) with
    (2*(x-y)+4*((x-y)*(x+y-1))*(u^2+u*v+v^2)) by ring.
  rewrite e. ring.
Qed.

Theorem isometry x y n :
    (price n|half x-half y) <-> (price n|x-y).
Proof.
  destruct (difference x y) as [u h]. rewrite h;split.
  - apply cancel.
  - intros [v e]. exists (v*(1+2*u)). rewrite e. ring.
Qed.

Lemma at_point n : (price (S n)|g (point n)).
Proof.
  destruct n as [|n].
  - exists 2;reflexivity.
  - change (price (S (S n))|g (2*chosen n)). rewrite !next,scale.
    destruct (proj2 (digit n)) as [t e]. exists t;rewrite e;ring.
Qed.

Theorem two_at_a_time n : exists u,0<=u<price n /\ forall x,
    (price (S n)|g x) <-> (price n|x-u).
Proof.
  exists (point n). split;[exact (proj1 (through n))|]. intro x.
  destruct (at_point n) as [w e]. rewrite next,integral in e.
  assert (t:half (point n)=w*price n) by nia.
  rewrite next,integral,<-isometry,t.
  split.
  - intros [r eq]. exists (r-w). nia.
  - intros [r eq]. exists (r+w). nia.
Qed.
