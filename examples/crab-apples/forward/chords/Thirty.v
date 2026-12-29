From Stdlib Require Import Reals Psatz.
Open Scope R_scope.

Definition g : R := (1 + sqrt 5) / 2.
Definition pick (x : R) (n : nat) : nat := if Req_EM_T x 4 then n else O.
Definition count (t : R) : nat :=
  (6 + pick (4 * t^2)%R 6 + pick (4 + 4 * t^2)%R 6
     + pick (2 * (1 + t^2 - t))%R 24
     + pick (2 * (1 + t^2 + t))%R 24)%nat.
Definition Shortest (t : R) : Prop :=
  4 <= 4 * t^2 /\ 4 <= 4 + 4 * t^2 /\
  4 <= 2 * (1 + t^2 - t) /\ 4 <= 2 * (1 + t^2 + t).

Theorem twin_ratio : /g = g - 1.
Proof.
  unfold g. pose proof (sqrt_pos 5). pose proof (sqrt_sqrt 5 ltac:(lra)).
  apply Rmult_eq_reg_l with (r := (1 + sqrt 5) / 2).
  - rewrite Rinv_r by lra. nra.
  - lra.
Qed.

Theorem plus_root (x : R) (pos : 0 < x) :
    x^2 = x + 1 <-> x = g.
Proof.
  unfold g. pose proof (sqrt_pos 5). pose proof (sqrt_sqrt 5 ltac:(lra)).
  assert (2 < sqrt 5) by nra. split.
  - intro Hx. assert ((2*x - (1+sqrt 5)) * (2*x - (1-sqrt 5)) = 0) by nra.
    apply Rmult_integral in H2. destruct H2; lra.
  - intros ->. nra.
Qed.

Theorem two_polynomials (t : R) (ht : 0 < t) :
    count t = 30%nat <-> t^2 = t + 1 \/ t^2 + t = 1.
Proof.
  unfold count, pick. repeat destruct Req_EM_T; split; intro Hx;
  try discriminate; try reflexivity; try (left; nra); try (right; nra);
  try (destruct Hx; nra); nra.
Qed.

Theorem thirty_iff (t : R) (ht : 0 < t) :
    count t = 30%nat <-> t = g \/ t = /g.
Proof.
  rewrite (two_polynomials t ht), (plus_root t ht), twin_ratio.
  pose proof (plus_root (t+1) ltac:(lra)) as E.
  split; intros [H|H]; try (left; assumption); right.
  - assert (t+1=g) by (apply E; nra). lra.
  - assert ((t+1)^2=t+1+1) by (apply E; lra). nra.
Qed.

Theorem edges_iff (t : R) (ht : 0 < t) :
    count t = 30%nat /\ Shortest t <-> t = g.
Proof.
  rewrite (two_polynomials t ht), <- (plus_root t ht).
  unfold Shortest. split.
  - intros [[A|B] [C [D [E F]]]]; lra.
  - intro A. split. left; exact A. repeat split; lra.
Qed.

Print Assumptions twin_ratio.
Print Assumptions plus_root.
Print Assumptions two_polynomials.
Print Assumptions thirty_iff.
Print Assumptions edges_iff.
