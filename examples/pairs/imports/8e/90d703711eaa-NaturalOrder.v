(* Degree bounds for integer functions, represented by Horner steps.
   The leading slot a is allowed to be zero. Shape d a f with a <> 0
   records exact degree d. No quotient ring or completion is needed. *)
From Stdlib Require Import Arith ZArith Lia.
Require PolynomialRows.
Open Scope Z_scope.
Definition curve := Z->Z.
Fixpoint shape (d:nat) (a:Z) (f:curve) : Prop :=
  match d with
  | O=>forall x,f x=a
  | S i=>exists g:curve,shape i a g /\ forall x,f x=f 0+x*g x
  end.
Definition within (d:nat) (f:curve) := exists a,shape d a f.
Definition degree (d:nat) (f:curve) := exists a,a<>0 /\ shape d a f.

Lemma like d a f g : shape d a f -> (forall x,f x=g x) -> shape d a g.
Proof.
  intros H E;destruct d.
  - intro x;rewrite <-E;apply H.
  - destruct H as [h [K J]]. exists h;split;auto.
    intro x;rewrite <- !E;apply J.
Qed.
Lemma horner d a f g c :
   shape d a g -> (forall x,f x=c+x*g x) -> shape (S d) a f.
Proof. intros H E;exists g;split;auto. intro x;rewrite (E x),(E 0);ring. Qed.

Lemma from_grade d a b c f : PolynomialRows.grade d a b c f -> shape d a f.
Proof.
  revert b c f. induction d;intros b c f G;[exact G|].
  destruct (proj2 (proj2 G) 0) as [g [H V]].
  apply (horner d a f g (f 0));[exact (IHd _ _ _ H)|].
  intro x;specialize (V x);lia.
Qed.
Lemma null_shape d : shape d 0 (fun _=>0).
Proof.
  induction d;[easy|]. apply (horner d 0 _ _ 0 IHd);intro;ring.
Qed.
Lemma promote d a f : shape d a f -> shape (S d) 0 f.
Proof.
  revert f. induction d;intros f H.
  - apply (horner 0 0 f (fun _=>0) a);[easy|]. intro x. rewrite H;ring.
  - destruct H as [g [G E]]. exists g;split;[now apply IHd|exact E].
Qed.
Lemma widen d j a f : (d<j)%nat -> shape d a f -> shape j 0 f.
Proof.
  intros L H. induction L;[exact (promote _ _ _ H)|exact (promote _ _ _ IHL)].
Qed.
Lemma shrink d f : shape (S d) 0 f -> within d f.
Proof.
  revert f. induction d;intros f [g [G E]].
  - exists (f 0);intro x. rewrite (E x),G;ring.
  - destruct (IHd g G) as [a A]. exists a,g;auto.
Qed.
Lemma stretch d a f c : shape d a f -> shape d (c*a) (fun x=>c*f x).
Proof.
  revert f;induction d;intros f H.
  - intro x;now rewrite H.
  - destruct H as [g [G E]].
    apply (horner _ _ _ _ (c*f 0) (IHd g G));intro x;rewrite (E x);ring.
Qed.
Lemma combine d a b f g : shape d a f -> shape d b g ->
   shape d (a+b) (fun x=>f x+g x).
Proof.
  revert f g. induction d;intros f g F G.
  - intro x;now rewrite F,G.
  - destruct F as [h [H E]]. destruct G as [u [U V]].
    apply (horner _ _ _ _ (f 0+g 0) (IHd _ _ H U)).
    intro x. rewrite (E x),(V x);ring.
Qed.
Lemma times d r a b f g : shape d a f -> shape r b g ->
    shape (d+r) (a*b) (fun x=>f x*g x).
Proof.
  revert f. induction d;intros f F G.
  - eapply like;[exact (stretch _ _ _ a G)|]. intro x;rewrite F;ring.
  - destruct F as [t [T L]].
    pose proof (widen r (S d+r) _ _ ltac:(lia) (stretch _ _ _ (f 0) G)) as U.
    assert (V:shape (S (d+r)) (a*b) (fun x=>x*(t x*g x)))
      by (apply (horner _ _ _ _ 0 (IHd _ T G));intro;ring).
    replace (a*b) with (0+a*b) by ring.
    eapply like;[exact (combine _ _ _ _ _ U V)|].
    intro x;rewrite (L x);ring.
Qed.

Lemma tiny d j f : (d<=j)%nat -> within d f -> within j f.
Proof. intros L H;induction L;auto. destruct IHL as [a A]. exists 0;now apply (promote m a). Qed.
Lemma mono d : shape d 1 (fun x=>x^Z.of_nat d).
Proof.
  induction d.
  - intro x;rewrite Nat2Z.inj_0,Z.pow_0_r;reflexivity.
  - apply (horner _ _ _ _ 0 IHd);intro x.
    rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;ring.
Qed.

Lemma eventual d a f : a<>0 -> shape d a f ->
    exists n,forall x,n<=x -> 0<Z.abs (f x).
Proof.
  revert f;induction d;intros f A F.
  - exists 0;intros. rewrite F;now apply Z.abs_pos.
  - destruct F as [g [G T]]. destruct (IHd _ A G) as [n N].
    exists (Z.max n (1+Z.abs (f 0))). intros x X.
    specialize (N x ltac:(lia)). rewrite (T x). nia.
Qed.
Lemma escapes d f : (0<d)%nat -> degree d f ->
   forall b,exists n,forall x,n<=x -> b<Z.abs (f x).
Proof.
  destruct d;[lia|]. intros _ [a [A [g [G T]]]] b.
  destruct (eventual _ _ _ A G) as [n N].
  exists (Z.max n (1+Z.abs b+Z.abs (f 0))). intros x X.
  specialize (N x ltac:(lia)). rewrite (T x). nia.
Qed.
Lemma slot_unique d a b f : shape d a f -> shape d b f -> a=b.
Proof.
  intros A B. destruct (Z.eq_dec a b);auto.
  pose proof (combine _ _ _ _ _ A (stretch _ _ _ (-1) B)) as T.
  destruct (eventual d (a+ -1*b) _ ltac:(lia) T) as [x X].
  specialize (X x ltac:(lia)). lia.
Qed.
Lemma classify d f : within d f ->
  (forall x,f x=0) \/ exists j,(j<=d)%nat /\ degree j f.
Proof.
  revert f. induction d;intros f [a A].
  - destruct (Z.eq_dec a 0) as [->|N];[now left|].
    right. exists 0%nat;split;[lia|]. exists a;auto.
  - destruct (Z.eq_dec a 0) as [->|N].
    + destruct (IHd f (shrink d _ A)) as [Z0|[j [L C]]];[now left|].
      right. exists j;split;auto.
    + right. exists (S d);split;[lia|]. exists a;auto.
Qed.

Lemma cancel_top d r a b f g :
  (r<=d)%nat -> shape d a f -> shape r b g ->
  shape d 0 (fun x=>b*f x-g x*(a*x^Z.of_nat (d-r))).
Proof.
  intros H F G. pose proof (times _ _ _ _ _ _ G (stretch _ _ _ a (mono (d-r)))) as W.
  replace (r+(d-r))%nat with d in W by lia.
  pose proof (combine _ _ _ _ _ (stretch _ _ _ b F) (stretch _ _ _ (-1) W)) as S0.
  replace (b*a+ -1*(b*(a*1))) with 0 in S0 by ring.
  eapply like;[exact S0|intro;ring].
Qed.

(* Integer division with a nonzero clearing multiplier. *)
Theorem divide d r f g : (0<r)%nat -> within d f -> degree r g ->
  exists u q h,u<>0 /\ within (d-r) q /\ within (r-1) h /\
    forall x,u*f x=g x*q x+h x.
Proof.
  intros R F G. revert f F.
  induction d as [d IH] using lt_wf_ind. intros f [a A].
  destruct (lt_dec d r) as [D|D].
  - exists 1,(fun _=>0),f. split;[lia|]. split;[exists 0;apply null_shape|].
    split;[apply (tiny d);[lia|exists a;assumption]|intro;ring].
  - destruct G as [b [B J]].
    pose proof (cancel_top d r a b f g ltac:(lia) A J) as C.
    destruct d as [|d];[lia|].
    destruct (IH d ltac:(lia) _ (shrink _ _ C)) as [u [q [h [U [Q [H E]]]]]].
    exists (u*b),(fun x=>q x+u*a*x^Z.of_nat (S d-r)),h.
    split;[nia|]. split.
    + destruct (tiny (d-r) (S d-r) q ltac:(lia) Q) as [v V].
      exists (v+u*a*1). exact (combine _ _ _ _ _ V (stretch _ _ _ (u*a) (mono (S d-r)))).
    + split;[exact H|]. intro x. specialize (E x).
      replace (u*b*f x) with
        (u*(b*f x-g x*(a*x^Z.of_nat (S d-r)))+g x*(u*a*x^Z.of_nat (S d-r))) by ring.
      rewrite E;ring.
Qed.
