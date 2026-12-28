From Stdlib Require Import Arith Bool List Lia.
Require Import CutMenus Score10 Twenty10 Advice10 Partition10 Hints10 Gap10.
Import ListNotations.

Definition clean q w m := forall i j,total w m i mod q=total w m j mod q -> i=j.
Theorem clean_floor q w m : 0<q -> clean q w m -> 3<=q.
Proof.
  intros p h. assert (l:forall i,total w m i mod q<q) by
    (intro i;apply Nat.mod_upper_bound;lia).
  assert (d:forall i j,i<>j->total w m i mod q<>total w m j mod q)
      by (intros i j ne e;exact (ne (h _ _ e))).
  pose proof (l A). pose proof (l B). pose proof (l C).
  pose proof (d A B ltac:(discriminate)). pose proof (d A C ltac:(discriminate)).
  pose proof (d B C ltac:(discriminate)). lia.
Qed.

Definition table (w:nat->nat) := map w (seq 0 10).
Theorem examples : table price=[0;0;1;1;7;7;3;3;9;9] /\
    table (adjacentMaker 1)=[0;0;1;1;3;3;0;1;10;10] /\
    table (adjacentMaker 0)=[0;0;10;10;0;1;3;3;1;1].
Proof. vm_compute;auto. Qed.
