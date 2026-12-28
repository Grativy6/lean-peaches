(* Supplied by trees.py. The proof checks the entire tree. *)
Require Import AffineRows.
Definition plan14 := (fork (fork (fork (live 0)
  (fork (live 2)
  (live 2)))
  (fork (fork (flat 2)
  (fork (fork (fork (fork (flat 10)
  (flat 11))
  (flat 8))
  (flat 6))
  (flat 4)))
  (fork (live 3)
  (live 3))))
  (fork (fork (live 1)
  (fork (live 4)
  (fork (live 6)
  (live 6))))
  (fork (fork (live 2)
  (live 2))
  (live 0)))).
Lemma checked14 : verify 14 11 3 plan14=true.
Proof. vm_compute; reflexivity. Qed.
