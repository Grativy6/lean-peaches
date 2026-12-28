From Stdlib Require Import Reals Psatz.
Open Scope R_scope.

Definition g (x:R) := (x*(x-1))^3+2*x+4.

Theorem no_real x : 0<g x.
Proof.
  unfold g. set (z:=x*(x-1)).
  destruct (Rle_dec x (-1)).
  - assert (ge:-2*x<=z) by (unfold z;nra).
    assert (0<=z*(z^2-1)) by (apply Rmult_le_pos;nra).
    nra.
  - pose proof (Rle_0_sqr (2*x-1)). pose proof (Rle_0_sqr (2*z-1)).
    assert (-1<=z) by (unfold z;nra).
    assert (0<=(z+1)*(z^2-z+1)) by
      (apply Rmult_le_pos;nra).
    nra.
Qed.
