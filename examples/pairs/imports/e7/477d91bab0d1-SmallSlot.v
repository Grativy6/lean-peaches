(* A lower-degree polynomial cannot vanish to unbounded binary
   precision on arbitrarily late hits. Work over the ordinary integers. *)
From Stdlib Require Import Arith ZArith Lia.
Require Import PolynomialRows SplitRows HighFactors NaturalOrder.
Require PairCut.
Open Scope Z_scope.

Section small.
Variable k d:nat.
Variable g:curve.
Hypotheses (D:(0<d)%nat) (G:degree d g) (V:valued k g)
  (minimal:forall j h,(j<d)%nat -> degree j h -> ~valued k h).

Lemma strip_factor r f : (0<r)%nat -> degree r f -> divides_count k f ->
   exists u q,u<>0 /\ (d<=r)%nat /\ degree (r-d) q /\ (forall x,u*f x=g x*q x).
Proof.
  intros R F C. destruct F as [a [A X]]. assert (F:degree r f) by (exists a;auto).
  assert (L:(d<=r)%nat).
  { destruct (lt_dec r d);[|lia]. exfalso. apply (minimal r f ltac:(lia) F).
    intro b. destruct (deep_factor k r _ R F C b) as [m M].
    destruct (V (Nat.max m b)) as [n [N [H P]]].
    exists n;split;[lia|]. split;[exact H|apply M;auto;lia]. }
  destruct (divide r d f g D (ex_intro _ a X) G) as [u [q [h [U [Q [H E]]]]]].
  assert (Z0:forall x,h x=0).
  { destruct (classify _ _ H) as [all|[j [J H1]]];[exact all|].
    exfalso. exact (minimal j h ltac:(lia) H1 (lower_remainder _ _ _ _ _ _ _ V R F C E)). }
  assert (Eq:forall x,u*f x=g x*q x) by (intro x;rewrite E,Z0;ring).
  exists u,q. split;[exact U|]. split;[exact L|]. split;[|exact Eq].
  destruct Q as [b B]. destruct G as [c [C0 G0]].
  pose proof (times _ _ _ _ _ _ G0 B) as T. replace (d+(r-d))%nat with r in T by lia.
  pose proof (slot_unique _ _ _ _ (stretch _ _ _ u X)
     (like _ _ _ _ T (fun x=>eq_sym (Eq x)))) as P.
  exists b;split;[nia|exact B].
Qed.

Lemma charges r f : degree r f -> divides_count k f ->
   exists e, 0<=e /\ jump f=e*jump g /\
      ((0<r)%nat -> 1<=e) /\ ((d<r)%nat -> 2<=e).
Proof.
  revert f. induction r as [r IH] using lt_wf_ind. intros f F C.
  destruct (Nat.eq_dec r 0) as [->|R].
  - exists 0. destruct F as [a [_ A]]. unfold jump. rewrite (A 1),(A 0);lia.
  - destruct (strip_factor r _ ltac:(lia) F C) as [u [q [U [L [Q Eq]]]]].
    destruct (divisors _ _ _ _ _ U C Eq) as [G1 Q1].
    destruct (IH (r-d)%nat ltac:(lia) q Q Q1) as [e [X [Y [J B]]]].
    destruct (base_nonzero _ _ C) as [A H].
    exists (e+1). rewrite (add_jump _ _ _ _ U A H Eq),Y.
    split;[lia|]. split;[ring|]. split;[lia|].
    intro;specialize (J ltac:(lia));lia.
Qed.
End small.

Lemma base k : degree k (poly k).
Proof. exists 1;split;[lia|exact (from_grade _ _ _ _ _ (monic k))]. Qed.
Lemma self k : divides_count k (poly k).
Proof. exists 1. split;[lia|intro;apply Z.divide_factor_r]. Qed.

Theorem no_smaller k d : (d<k)%nat -> forall g,degree d g -> ~valued k g.
Proof.
  induction d as [d IH] using lt_wf_ind. intros L g G A.
  destruct (Nat.eq_dec d 0) as [->|D].
  - destruct G as [a [N E]].
    destruct (A (S (depth a))) as [n [_ [_ P]]].
    rewrite (E (Z.of_nat n)) in P.
    pose proof (high_dvd a _ N P);lia.
  - assert (M:forall j h,(j<d)%nat -> degree j h -> ~valued k h)
      by (intros j h J;apply (IH j J ltac:(lia))).
    destruct (charges k d g ltac:(lia) G A M k _ (base k) (self k))
      as [e [_ [U [_ E]]]].
    specialize (E L). rewrite jump_poly in U by lia.
    assert (T:(e|1)) by (rewrite U;apply Z.divide_factor_l).
    apply Z.divide_1_r in T. lia.
Qed.

(* Reduce any polynomial with this property by the monic count.
   The remainder has to be zero. *)
Theorem whole_factor k d f : (0<k)%nat -> within d f -> valued k f ->
   exists u q,u<>0 /\ within (d-k) q /\ forall x,u*f x=poly k x*q x.
Proof.
  intros K H V.
  destruct (divide _ _ _ _ K H (base k)) as [u [q [r [U [Q [R E]]]]]].
  assert (VR:valued k r).
  { intro b. destruct (deep_factor k k _ K (base k) (self k) b) as [n N].
    destruct (V (Nat.max b n)) as [x [X [P D]]].
    exists x;split;[lia|]. split;[assumption|].
    replace (r (Z.of_nat x)) with
       (u*f (Z.of_nat x)-poly k (Z.of_nat x)*q (Z.of_nat x)) by (rewrite E;ring).
    apply Z.divide_sub_r;[apply Z.divide_mul_r;apply (lower _ _ _ (Nat.le_max_l _ _) D)|].
    apply Z.divide_mul_l,N;auto;lia. }
  destruct (classify _ _ R) as [all|[j [J T]]].
  - exists u,q;split;[exact U|]. split;[exact Q|]. intro x;rewrite E,all;ring.
  - exfalso. exact (no_smaller k j ltac:(lia) r T VR).
Qed.
