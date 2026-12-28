(* When the interval is full, the cheapest first report is forced
   up to permuting names. Every aligned slot is monochromatic. *)
From Stdlib Require Import Arith PeanoNat Bool Lia List.
Require Import PrefixRead.
Import ListNotations.

Lemma full p (f:Word) : small p p f ->
   (forall i j,i<p -> j<p -> f i=f j -> i=j) ->
   forall y,y<p -> exists i,i<p /\ f i=y.
Proof.
  intros B I y Y.
  destruct (in_dec Nat.eq_dec y (map f (seq 0 p))) as [M|M].
  - apply in_map_iff in M as [x [E L]]. apply in_seq in L. exists x;split;auto;lia.
  - assert (N : forall x,x<p -> f x<>y).
    { intros x X <-. apply M. apply in_map,in_seq;lia. }
    assert (D : S p<=p).
    { apply (fit _ _ (fun i=>if i<?p then f i else y)).
      - intros i L. destruct (Nat.ltb_spec i p);auto.
      - intros i j X Z. destruct (Nat.ltb_spec i p),(Nat.ltb_spec j p);intro E.
        + auto.
        + exfalso;apply (N i);easy.
        + exfalso;apply (N j);easy.
        + lia. }
    lia.
Qed.

Lemma inside p q i t : i<p -> t<q -> i*q+t<p*q.
Proof. intros;nia. Qed.
Lemma phase p q f t :
  early (p*q) q f -> t<q ->
  forall i j,i<p -> j<p -> f (i*q+t)=f (j*q+t) -> i=j.
Proof.
  intros A T i j I J E. apply early_iff in A.
  destruct (Nat.lt_trichotomy i j) as [L|[L|L]];[|easy|].
  - specialize (A _ _ (inside p q i t I T) (inside p q j t J T) ltac:(nia) E). nia.
  - specialize (A _ _ (inside p q j t J T) (inside p q i t I T) ltac:(nia) (eq_sym E)). nia.
Qed.
Theorem rigid p q f : small (p*q) p f -> early (p*q) q f ->
   forall t i,t<q -> i<p -> f (i*q+t)=f (i*q).
Proof.
  intros B A t. induction i using lt_wf_ind. intros T I.
  assert (M : small p p (fun j=>f (j*q+t))).
  { intros j J. apply B,inside;easy. }
  destruct (full p _ M (phase p q f t A T) (f (i*q)) (B (i*q) ltac:(nia))) as [j [J E]].
  destruct (Nat.lt_trichotomy i j) as [L|[L|L]].
  - apply early_iff in A.
    specialize (A (i*q) _ ltac:(nia) (inside p q j t J T) ltac:(nia) (eq_sym E));nia.
  - now subst j.
  - pose proof (H _ L T J) as F. rewrite F in E.
    pose proof (phase p q f 0 A ltac:(lia) j i J I) as Q.
    rewrite !Nat.add_0_r in Q. specialize (Q E);lia.
Qed.

Definition same_slot p q (f:Word) :=
  forall i j,i<p*q -> j<p*q -> (f i=f j <-> i/q=j/q).
Theorem forced p q f : 0<q -> small (p*q) p f -> early (p*q) q f -> same_slot p q f.
Proof.
  intros Q P A i j I J.
  assert (E : forall x,x<p*q -> f x=f (x/q*q)).
  { intros x X. pose proof (rigid _ _ _ P A (x mod q) (x/q)
      (Nat.mod_upper_bound x q ltac:(lia)) (Nat.Div0.div_lt_upper_bound x q p ltac:(nia))) as R.
    replace (x/q*q+x mod q) with x in R by (pose proof (Nat.div_mod x q ltac:(lia));nia).
    exact R. }
  rewrite (E _ I),(E _ J). split;[|now intros ->]. intro H.
  apply (phase p q f 0 A ltac:(lia));[apply Nat.Div0.div_lt_upper_bound;nia|apply Nat.Div0.div_lt_upper_bound;nia|].
  now rewrite !Nat.add_0_r.
Qed.
