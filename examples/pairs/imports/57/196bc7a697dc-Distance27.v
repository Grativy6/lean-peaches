(* All candidates in the price statements lie in the stipulated
   positive interval. Signed arithmetic keeps the backward rows exact. *)
From Stdlib Require Import ZArith Lia List.
Import ListNotations.
Open Scope Z_scope.

Definition permitted x := 888030<x /\ x<=1332044.
Definition truth := 1285624.
Definition effective (m:Z) := Z.lcm m 420 / 420.
Fixpoint stride (p:list Z) : Z :=
  match p with []=>1 | m::tail=>Z.lcm (effective m) (stride tail) end.

Definition same (p:list Z) x y :=
  forall m,In m p -> (420*x) mod m=(420*y) mod m.
Definition valid (p:list Z) := forall m,In m p -> 0<m.
Definition only (p:list Z) := forall x,permitted x -> same p x truth -> x=truth.
Definition all_counts (p:list Z) :=
  forall x y, permitted x -> permitted y -> same p x y -> x=y.

Lemma scaled m : Z.lcm m 420 = effective m * 420.
Proof.
  pose proof (proj2 (proj1 (Z.lcm_divide_iff m 420 _) (Z.divide_refl _))) as D.
  destruct D as [q D]. unfold effective. rewrite D,Z.div_mul by lia. reflexivity.
Qed.

Lemma effective_pos m : 0<m -> 0<effective m.
Proof.
  intro h. pose proof (Z.lcm_nonneg m 420). pose proof (scaled m).
  pose proof (Z.lcm_eq_0 m 420). lia.
Qed.
Lemma stride_pos p : valid p -> 0<stride p.
Proof.
  induction p as [|m p I];intro h;cbn [stride];[lia|].
  pose proof (effective_pos m (h m (or_introl eq_refl))).
  specialize (I (fun n a=>h n (or_intror a))).
  pose proof (Z.lcm_nonneg (effective m) (stride p)).
  pose proof (Z.lcm_eq_0 (effective m) (stride p)). lia.
Qed.

Lemma one m x y : 0<m ->
   ((420*x) mod m=(420*y) mod m <-> (effective m | x-y)).
Proof.
  intro h.
  assert (A:(420*x) mod m=(420*y) mod m <-> (m|420*(x-y))).
  { rewrite Z.mul_sub_distr_l. split.
    - intro a. rewrite <-Z.mod_divide by lia.
      rewrite Zminus_mod,a,Z.sub_diag,Z.mod_0_l by lia. reflexivity.
    - intros [q e]. replace (420*x) with (420*y+q*m) by lia. now rewrite Z.mod_add by lia. }
  rewrite A. split.
  - intro d. assert (D:(Z.lcm m 420|420*(x-y))).
    { apply Z.lcm_divide_iff;split;[exact d|apply Z.divide_factor_l]. }
    destruct D as [q E]. exists q. apply (proj1 (Z.mul_cancel_l _ _ 420 ltac:(lia))).
    rewrite E,scaled. ring.
  - intros [q eq]. rewrite eq. assert (D:(Z.lcm m 420|420*(q*effective m))).
    { exists q. rewrite scaled. ring. }
    exact (proj1 (proj1 (Z.lcm_divide_iff _ _ _) D)).
Qed.

Theorem spaced p : valid p -> forall x y,same p x y <-> (stride p|x-y).
Proof.
  induction p as [|m p I];intros h x y;cbn [stride].
  - split;[intro; apply Z.divide_1_l|intros _ j a;contradiction].
  - rewrite Z.lcm_divide_iff, <-(I (fun n a=>h n (or_intror a))),
        <-(one m x y (h m (or_introl eq_refl))).
    split.
    + intro u. split;[apply u;now left|intros j a;apply u;now right].
    + intros [a b] j [<-|q]; [assumption|now apply b].
Qed.

Lemma smaller a d : 0<a -> (a|d) -> d<>0 -> a<=d \/ a<= -d.
Proof.
  intros h e n. destruct (Z_lt_ge_dec 0 d).
  - left. apply Z.divide_pos_le;assumption.
  - right. apply Z.divide_pos_le;[lia|now apply Z.divide_opp_r].
Qed.

Theorem actual_price p : valid p -> (only p <-> 397594<=stride p).
Proof.
  intro h. pose proof (stride_pos p h) as z. unfold only,truth,permitted. split.
  - intro ok. destruct (Z_lt_ge_dec (stride p) 397594);[|lia].
    assert (a:same p (1285624-stride p) 1285624).
    { apply (proj2 (spaced _ h _ _)). exists (-1). ring. }
    pose proof (ok (1285624-stride p) ltac:(lia) a). lia.
  - intros cost x l a. apply (proj1 (spaced _ h _ _)) in a.
    destruct (Z.eq_dec x 1285624);[assumption|]. pose proof (smaller _ _ z a ltac:(lia)). lia.
Qed.

Theorem uniform_price p : valid p -> (all_counts p <-> 444014<=stride p).
Proof.
  intro h. pose proof (stride_pos p h) as z. unfold all_counts,permitted. split.
  - intro ok. destruct (Z_lt_ge_dec (stride p) 444014);[|lia].
    assert (a:same p (888031+stride p) 888031).
    { apply (proj2 (spaced _ h _ _)). exists 1. ring. }
    pose proof (ok (888031+stride p) 888031 ltac:(lia) ltac:(lia) a). lia.
  - intros cost x y l r a. apply (proj1 (spaced _ h _ _)) in a.
    destruct (Z.eq_dec x y);[assumption|]. pose proof (smaller _ _ z a ltac:(lia)). lia.
Qed.
