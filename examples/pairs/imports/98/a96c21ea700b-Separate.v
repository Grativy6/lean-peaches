(* Keep two specified samples while dividing out any other one. *)
From Stdlib Require Import List ZArith Arith Lia.
Require Import PolynomialRows SplitRows.
Import ListNotations.
Open Scope Z_scope.

Definition apart w (s:list nat) := forall x, In x s -> forall y, In y s ->
    x<>y -> ~(bits (S w) | Z.of_nat x-Z.of_nat y).
Definition paid (s:list nat) (f:Z->Z) r := forall x, In x s ->
    (bits r | f (Z.of_nat x)).

Lemma peel d w r t s l b c f :
   grade (S (S d)) 1 b c f -> paid s f (r+(S d)*w) -> apart w s ->
   In t s -> incl l s -> ~In t l ->
   exists g e, grade (S d) 1 (b+Z.of_nat t) e g /\ paid l g (r+d*w) /\ apart w l.
Proof.
  intros [_ [_ P]] H A T I N.
  destruct (P (Z.of_nat t)) as [g [G E]]. rewrite Z.mul_1_l in G.
  eexists g,_. split;[exact G|]. split.
  - intros x X. assert (x<>t) by (intro;subst;auto).
    destruct (far _ _ (A x (I _ X) t T H0)) as [D L].
    eapply (strip _ _ _ (r+S d*w) D);[nia|].
    rewrite <-E. apply Z.divide_sub_r;apply H;auto.
  - intros x X y Y. apply A;auto.
Qed.

Lemma line b c f : grade 1 1 b c f -> forall x, f x=b+x.
Proof.
  intros [P [_ D]] x. destruct (D 0) as [g [G E]].
  specialize (E x). rewrite (P eq_refl),G in E. lia.
Qed.

Lemma third (x y:nat) s : NoDup s -> (2<length s)%nat ->
  exists t l, In t s /\ incl l s /\ ~In t l /\ NoDup l /\
    length s=S (length l) /\ (In x s -> In x l) /\ (In y s -> In y l).
Proof.
  intros N L.
  assert (D0:forall z:nat, {~In z [x;y]}+{~~In z [x;y]}) by
    (intro z; destruct (in_dec Nat.eq_dec z [x;y]);auto).
  destruct (Exists_dec (fun z => ~In z [x;y]) s D0) as [E|E].
  - apply Exists_exists in E as [t [T D]].
    destruct (in_split _ _ T) as [u [v ->]].
    destruct (NoDup_remove u v t N) as [A B].
    exists t,(u++v). split;[exact T|].
    split;[intros z Z;apply in_app_iff in Z;apply in_app_iff;cbn;tauto|].
    repeat split;auto.
    + rewrite !length_app. cbn. lia.
    + rewrite !in_app_iff. cbn in *. intuition congruence.
    + rewrite !in_app_iff. cbn in *. intuition congruence.
  - assert (incl s [x;y]) as U.
    { intros z Z. destruct (in_dec Nat.eq_dec z [x;y]);[auto|].
      exfalso. apply E,Exists_exists. exists z;auto. }
    pose proof (NoDup_incl_length N U). cbn in H. lia.

Qed.

Lemma together d w r x y s b c f :
    grade (S d) 1 b c f -> paid s f (r+d*w) -> apart w s ->
    (S d < length s)%nat -> NoDup s -> In x s -> In y s ->
    (bits r | Z.of_nat x-Z.of_nat y).
Proof.
  revert s b c f. induction d;intros s b c f P H A M N X Y.
  - replace (r+0*w)%nat with r in H by lia.
    pose proof (Z.divide_sub_r _ _ _ (H x X) (H y Y)) as V.
    rewrite !(line _ _ _ P) in V. replace (Z.of_nat x-Z.of_nat y) with (b+Z.of_nat x-(b+Z.of_nat y)) by ring. exact V.
  - destruct (third x y s N ltac:(lia)) as [t [l [T [I [B [U [L [G J]]]]]]]].
    destruct (peel d w r t s l _ _ _ P H A T I B) as [g [e [Q [F D]]]].
    exact (IHd l _ _ _ Q F D ltac:(lia) U (G X) (J Y)).
Qed.

Lemma diagonal d w r x s b c f :
    grade (S d) 1 b c f -> paid s f (r+d*w) -> apart w s ->
    (d < length s)%nat -> NoDup s ->
    (forall t, In t s -> (bits r | Z.of_nat x-Z.of_nat t)) ->
    (bits r | b+Z.of_nat (S d)*Z.of_nat x).
Proof.
  revert s b c f. induction d;intros [|t l] b c f P H A M N S0;
    cbn [length] in M;try lia.
  - replace (r+0*w)%nat with r in H by lia.
    pose proof (Z.divide_add_r _ _ _ (H t (or_introl eq_refl)) (S0 t (or_introl eq_refl))) as V.
    rewrite (line _ _ _ P) in V.
    replace (b+Z.of_nat 1*Z.of_nat x) with (b+Z.of_nat t+(Z.of_nat x-Z.of_nat t)) by (replace (Z.of_nat 1) with 1 by reflexivity;ring).
    exact V.
  - apply NoDup_cons_iff in N as [B U].
    assert (T:In t (t::l)) by (left;reflexivity).
    assert (I:incl l (t::l)) by (intros z Z;right;auto).
    destruct (peel d w r t _ _ _ _ _ P H A T I B) as [g [e [Q [F D]]]].
    pose proof (IHd l _ _ _ Q F D ltac:(lia) U (fun y Y=>S0 y (I y Y))) as V.
    pose proof (Z.divide_add_r _ _ _ V (S0 t T)) as R.
    replace (b+Z.of_nat (S (S d))*Z.of_nat x) with
       (b+Z.of_nat t+Z.of_nat (S d)*Z.of_nat x+(Z.of_nat x-Z.of_nat t)) by
       (rewrite !Nat2Z.inj_succ;ring). exact R.
Qed.
