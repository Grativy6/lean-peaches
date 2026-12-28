From Stdlib Require Import Arith List Bool Lia.
Require Import Prune10.

Lemma closed : existsb passed (seq 0 20) = false.
Proof. vm_compute;reflexivity. Qed.

Theorem none_small q : q<20 -> passed q=false.
Proof.
  intro h. apply Bool.not_true_iff_false. intro a.
  assert (e:existsb passed (seq 0 20)=true).
  { apply existsb_exists. exists q. split;[apply in_seq;lia|assumption]. }
  rewrite closed in e. discriminate.
Qed.
