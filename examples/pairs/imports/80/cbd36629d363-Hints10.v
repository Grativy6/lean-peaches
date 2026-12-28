From Stdlib Require Import Arith Bool List Lia.
Require Import Score10 Advice10 Rotate10 Partition10.
Open Scope bool_scope.

Definition binary (t:Hint) := forall h,phase h-> t h<=1.
Definition tier a b c d :=
  if (a=?b)&&(b=?c)&&(c=?d) then 20
  else if (a=?c)&&(b=?d) then 15
  else if ((a=?b)&&(c=?d)) || ((a=?d)&&(b=?c)) then 12 else 19.

Theorem cases_four a b c d : a<=1 -> b<=1 -> c<=1 -> d<=1 ->
    sharp a b c d (tier a b c d).
Proof.
  intros p q r s.
  assert (A:a=0 \/ a=1) by lia. assert (B:b=0 \/ b=1) by lia.
  assert (C:c=0 \/ c=1) by lia. assert (D:d=0 \/ d=1) by lia.
  destruct A as [-> | ->],B as [-> | ->],C as [-> | ->],D as [-> | ->].
  - exact (shared_rate 0).
  - exact (isolated_rate 0 1 ltac:(lia)).
  - exact (spin _ _ _ _ _ (isolated_rate 0 1 ltac:(lia))).
  - exact (adjacent_rate 0 1 ltac:(lia)).
  - exact (spin _ _ _ _ _ (spin _ _ _ _ _ (isolated_rate 0 1 ltac:(lia)))).
  - exact (opposite_rate 0 1 ltac:(lia)).
  - exact (spin _ _ _ _ _ (adjacent_rate 0 1 ltac:(lia))).
  - exact (spin _ _ _ _ _ (spin _ _ _ _ _ (spin _ _ _ _ _ (isolated_rate 1 0 ltac:(lia))))).
  - exact (spin _ _ _ _ _ (spin _ _ _ _ _ (spin _ _ _ _ _ (isolated_rate 0 1 ltac:(lia))))).
  - exact (spin _ _ _ _ _ (spin _ _ _ _ _ (spin _ _ _ _ _ (adjacent_rate 0 1 ltac:(lia))))).
  - exact (spin _ _ _ _ _ (opposite_rate 0 1 ltac:(lia))).
  - exact (spin _ _ _ _ _ (spin _ _ _ _ _ (isolated_rate 1 0 ltac:(lia)))).
  - exact (spin _ _ _ _ _ (spin _ _ _ _ _ (adjacent_rate 0 1 ltac:(lia)))).
  - exact (spin _ _ _ _ _ (isolated_rate 1 0 ltac:(lia))).
  - exact (isolated_rate 1 0 ltac:(lia)).
  - exact (shared_rate 1).
Qed.

Theorem all_bits t : binary t -> forall u,budget t u <-> tier (t 2) (t 4) (t 8) (t 6)<=u.
Proof.
  intro h. apply enough_for.
  - unfold tier. repeat match goal with |-context[if ?a then _ else _]=> destruct a end;lia.
  - apply cases_four; apply h;unfold phase;lia.
Qed.

Theorem adjacent u : budget bestBit u <-> 12<=u.
Proof. exact (enough_for bestBit 12 ltac:(lia) (adjacent_rate 1 0 ltac:(lia)) u). Qed.
Theorem one_out u : budget except u <-> 19<=u.
Proof. exact (enough_for except 19 ltac:(lia) (isolated_rate 0 1 ltac:(lia)) u). Qed.
