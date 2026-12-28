From Stdlib Require Import List ZArith Lia Arith.
Require Import ZeroLabels ActualBytes.
Import ListNotations.
Open Scope Z_scope.

Definition separates k m :=
   forall a b, ending k a -> ending k b -> Z.land m a=Z.land m b -> a=b.
Definition keeps (m core:Z) := Z.land m core=core.
Definition scan (xs:list Z) core :=
  forallb (fun t=>let m:=Z.of_nat t in
     Bool.eqb (apart (map (Z.land m) (map low xs))) (Z.land m core =? core)) (seq 0 256).

Lemma exact_mask k w xs core (data:Data k w xs) (ok:scan xs core=true) m
    (small:0<=m<256) : separates k m <-> keeps m core.
Proof.
  unfold scan in ok. rewrite forallb_forall in ok.
  assert (inside:In (Z.to_nat m) (seq 0 256)) by (apply in_seq;lia).
  specialize (ok _ inside). rewrite Z2Nat.id in ok by lia.
  apply Bool.eqb_prop in ok.
  unfold keeps,separates. rewrite <-Z.eqb_eq,<-ok,distinct,project by exact (unique data).
  split;intros h a b ha hb.
  - exact (h a b ((proj2 (labels _ _ _ data a)) ha) ((proj2 (labels _ _ _ data b)) hb)).
  - exact (h a b ((proj1 (labels _ _ _ data a)) ha) ((proj1 (labels _ _ _ data b)) hb)).
Qed.

Lemma all18 : scan representatives18 143=true.
Proof. vm_compute;reflexivity. Qed.
Lemma all20 : scan representatives20 175=true.
Proof. vm_compute;reflexivity. Qed.

Theorem mask18 m (small:0<=m<256) : separates 18 m <-> keeps m 143.
Proof. exact (exact_mask _ _ _ _ data18 all18 m small). Qed.
Theorem mask20 m (small:0<=m<256) : separates 20 m <-> keeps m 175.
Proof. exact (exact_mask _ _ _ _ data20 all20 m small). Qed.
