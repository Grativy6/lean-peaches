(* Encode a short integer polynomial after dividing by the partner's
   power of two. The code width is independent of that power. *)
From Stdlib Require Import Arith List ZArith Lia.
Require Import LiftBits WordRows LocalSamples Denominators IntegerForms Canonical53
  Partners ProductWords Samples53 FiniteBoxes.
Import ListNotations.
Open Scope Z_scope.

Definition bound (u v:Z) (p:pol) := forall x,In x p -> Z.abs x<=u*2^v.
Definition scale k := 2^(4*Z.of_nat k).
Definition span k u := Z.to_nat (2*(scale k*u)+1).
Definition encode k u d (x:Z) := Z.to_nat (scale k*u+(scale k*x)/2^d).
Definition limit k u d x := Z.abs x<=u*2^d /\ (2^d|scale k*x).
Definition room k u d p := length p=k /\ forall x,In x p -> limit k u d x.

Lemma price k u d x (pos:0<=d) (h:limit k u d x) :
  let y:=scale k*u+scale k*x/2^d in
  (0<=y<=2*(scale k*u)) /\ scale k*x=(y-scale k*u)*2^d.
Proof.
  intros y. destruct h as [small [a eq]].
  assert (pd:0<2^d) by (apply Z.pow_pos_nonneg;lia).
  assert (ps:0<scale k) by (apply Z.pow_pos_nonneg;lia).
  assert (v:y=scale k*u+a) by (unfold y;rewrite eq,Z.div_mul by lia;ring).
  apply Z.abs_le in small.
  assert (left: -(scale k*u)<=a).
  { apply (proj2 (Z.mul_le_mono_pos_r _ _ _ pd)).
    rewrite <-eq. pose proof (Z.mul_le_mono_nonneg_l _ _ (scale k) ltac:(lia) (proj1 small));nia. }
  assert (right: a<=scale k*u).
  { apply (proj2 (Z.mul_le_mono_pos_r _ _ _ pd)).
    rewrite <-eq. pose proof (Z.mul_le_mono_nonneg_l _ _ (scale k) ltac:(lia) (proj2 small));nia. }
  split;[lia|]. now rewrite v,Z.add_comm,Z.add_simpl_r.
Qed.

Lemma fits_in k u d p (pos:0<=d) (ok:room k u d p) :
    In (map (encode k u d) p) (box k (span k u)).
Proof.
  destruct ok as [len all]. apply member. split;[now rewrite length_map|].
  intros a e. apply in_map_iff in e. destruct e as [x [<- m]].
  destruct (price _ _ _ _ pos (all x m)) as [l _]. unfold span,encode;lia.
Qed.

Lemma only k u d x y (pos:0<=d) (p:limit k u d x) (q:limit k u d y)
    (eq:encode k u d x=encode k u d y) : x=y.
Proof.
  pose proof (price _ _ _ _ pos p) as [px a].
  pose proof (price _ _ _ _ pos q) as [py b].
  apply (Z.mul_reg_l _ _ (scale k));[unfold scale;pose proof (Z.pow_pos_nonneg 2 (4*Z.of_nat k) ltac:(lia) ltac:(lia));lia|].
  rewrite a,b. unfold encode in eq. f_equal. lia.
Qed.

Lemma list_equal k u d p q (pos:0<=d) (left:forall a,In a p -> limit k u d a)
    (right:forall a,In a q -> limit k u d a)
    (eq:map (encode k u d) p=map (encode k u d) q) : p=q.
Proof.
  revert q eq right. induction p as [|a p ih];intros [|b q] eq right;cbn in eq;try discriminate;[reflexivity|].
  injection eq as h s. f_equal.
  - exact (only _ _ _ _ _ pos (left a (in_eq _ _)) (right b (in_eq _ _)) h).
  - apply ih;try assumption;intros;[apply left|apply right];now right.
Qed.

Definition arch_bound f n places :=
  forall p,family f n p ->
  exists (c:nat) (u:Z), 0<=u /\
  forall m,(0<m)%nat -> exists code:vec->list nat,
    (forall x,fits n m x -> within places (c*m)%nat (code x)) /\
    forall x y,fits n m x -> fits n m y -> code x=code y ->
      forall v d,pair f (input p n y) v d ->
      bound u d (red f (mulp (input p n x) v)).

Definition local_code n (z:vec) (p:pol) :=
   map (fun i=>depth (val p (z i))) (seq 1 n).
Definition last_order (z:vec) p := depth (val p (z O)).
Lemma portion n z p q (eq:local_code n z p=local_code n z q)
    (min:(last_order z p<=last_order z q)%nat) i (hi:(i<S n)%nat) :
    (depth (val p (z i))<=depth (val q (z i)))%nat.
Proof.
  destruct i as [|i];[exact min|]. unfold local_code in eq.
  assert (use:forall vs:list nat,
    map (fun k=>depth (val p (z k))) vs=map (fun k=>depth (val q (z k))) vs ->
      In (S i) vs->depth (val p (z (S i)))=depth (val q (z (S i)))).
  { induction vs as [|a vs ih];[intros _ []|].
    intros h [j|m];cbn in h;injection h as a0 b.
    - now subst a.
    - now apply ih. }
  enough (depth (val p (z (S i)))=depth (val q (z (S i)))) by lia.
  apply (use _ eq). apply in_seq;lia.
Qed.
