(* Read a candidate tree stored least significant digit first. A bad
   decoding cannot prove a count, since the entire tree must pass again. *)
From Stdlib Require Import ZArith Arith Lia List.
Require Import CensusTree BranchModel MixedTail WholeCount.
Import ListNotations.
Open Scope Z_scope.

Definition pop (n:Z) (w:Z) := Z.to_nat (Z.land w (Z.ones n)).
Definition terminal_word z :=
   stop (pop 6 z) (pop 6 (Z.shiftr z 6))
        (negb (Z.land (Z.shiftr z 12) 3=?0))
        (pop 5 (Z.shiftr z 14)) (Z.land (Z.shiftr z 19) (Z.ones 24)).

Fixpoint takeTree f (z:Z) :=
 match f with
 | O=>(finish (stop O O false O 0),0)
 | S i=>
    let tail:=Z.shiftr z 1 in
    if Z.odd z then (finish (terminal_word tail),Z.shiftr z 44)
    else let '(p,b):=takeTree i tail in
         let '(q,c):=takeTree i b in
         (fork p q,c)
 end.

Definition attempt k n z :=
  let '(t,r):=takeTree 17 z in
  (r=?0) && (roots k 0 0 t=?n) && approve k 0 0 t.
Lemma replay k n z : attempt k n z=true -> forall q,(55<=q)%nat -> precise k q n.
Proof.
  unfold attempt;destruct (takeTree _ _) as [t r].
  rewrite !Bool.andb_true_iff,!Z.eqb_eq. intros [[_ <-] X] q L.
  apply end_list;assumption.
Qed.

Definition row n (cost:nat->Z) z := attempt n (Z.of_nat n-cost n) z.
Fixpoint many n cost zs :=
 match zs with
 | []=>true
 | z::us=>row n cost z && many (S n) cost us
 end.
Definition claim a b cost :=
 forall k,(a<=k<b)%nat -> forall q,(55<=q)%nat -> precise k q (Z.of_nat k-cost k).
Lemma span_ok a cost zs :
  many a cost zs=true -> claim a (a+length zs) cost.
Proof.
  revert a;induction zs as [|z zs I];intros a H k B;cbn [length] in B;[lia|].
  cbn [many] in H. apply Bool.andb_true_iff in H as [C D].
  destruct (Nat.eq_dec k a) as [->|N].
  - exact (replay _ _ _ C).
  - apply (I _ D);lia.
Qed.
Lemma join a b c cost : claim a b cost -> claim b c cost -> claim a c cost.
Proof.
  intros A B k H. destruct (Nat.ltb_spec k b);[apply A|apply B];lia.
Qed.
