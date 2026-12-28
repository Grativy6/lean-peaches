From Stdlib Require Import List Arith Lia.
Require Import Score10 Twenty10 Prune10 Scale10 Couple10 Limits10.

Theorem minimal q : 0<q -> forall w,distinct q w -> 20<=q.
Proof.
  intros h w ok. destruct (le_dec 20 q) as [f|f];[exact f|].
  destruct (normal _ _ h ltac:(lia) (proj1 (reduction q w) ok)) as [g [u [e [a b]]]].
  assert (p:passed q=true).
  { apply existsb_exists. exists (g 2). exact (conj a (detected q g u e b)). }
  rewrite (none_small q ltac:(lia)) in p. discriminate.
Qed.

Theorem price_equivalence u : (exists q,0<q /\ q<=u /\ exists w,distinct q w) <-> 20<=u.
Proof.
  split.
  - intros [q [p [l [w h]]]]. exact (Nat.le_trans _ _ _ (minimal q p w h) l).
  - intro l. exists 20. split;[lia|]. split;[assumption|]. exists price. exact works.
Qed.
