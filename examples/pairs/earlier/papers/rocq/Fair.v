From Stdlib Require Import Arith Bool ZArith Lia.
Require Import PieFair.
Definition sign k : Row := fun _ => (2*Z.of_nat k)%Z.
Definition ledger k t : Row := fun i =>
 if i mod 2 =? 0 then Z.of_nat t else (2*Z.of_nat k-Z.of_nat t)%Z.
Lemma works k t : t<=2*k -> Fits 6 (sign k) (ledger k t).
Proof.
 intro Le. split.
 - intros i _. unfold ledger. destruct (i mod 2 =? 0);lia.
 - split; [|reflexivity].
   intros i _. unfold ledger,sign. pose proof (twice i). pose proof (twice (S i)).
   destruct (i mod 2 =? 0) eqn:X,(S i mod 2 =? 0) eqn:Y;
    first [apply Nat.eqb_eq in X|apply Nat.eqb_neq in X];
    first [apply Nat.eqb_eq in Y|apply Nat.eqb_neq in Y];lia.
Qed.
Theorem range_iff k v : feasible 6 (sign k) v <-> (0<=v<=2*Z.of_nat k)%Z.
Proof.
 split.
 - intros [x [[P [H _]] <-]]. pose proof (P 0 ltac:(lia)). pose proof (P 1 ltac:(lia)).
   specialize (H 0 ltac:(lia)). unfold sign in H. lia.
 - intros [U V]. exists (ledger k (Z.to_nat v)). split; [apply works;lia|].
   change (Z.of_nat (Z.to_nat v)=v). lia.
Qed.
Theorem limit k v : feasible 6 (sign k) v <-> (0<=v<=Z.of_nat k+Z.of_nat k)%Z.
Proof. rewrite range_iff; lia. Qed.
Definition first k (x:Row) :=
 if Z.leb (2*(Z.of_nat k+1)) (x 0+x 2) then 1 else 0.
Definition second k (x:Row) :=
 if Z.leb (2*(Z.of_nat k+1)) (x 1+x 3) then 1 else 0.
Lemma bands k t :
 first k (ledger k t)=(if k <? t then 1 else 0) /\
 second k (ledger k t)=(if t <? k then 1 else 0).
Proof.
 unfold first,second,ledger.
 change ((if Z.leb (2*(Z.of_nat k+1)) (Z.of_nat t+Z.of_nat t) then 1 else 0)=
    (if k <? t then 1 else 0) /\
    (if Z.leb (2*(Z.of_nat k+1)) ((2*Z.of_nat k-Z.of_nat t)+(2*Z.of_nat k-Z.of_nat t))
      then 1 else 0)=(if t <? k then 1 else 0)).
 split; destruct Z.leb eqn:E; destruct Nat.ltb eqn:F;
   first [apply Z.leb_le in E|apply Z.leb_gt in E];
   first [apply Nat.ltb_lt in F|apply Nat.ltb_ge in F];lia.
Qed.
Theorem both_low k x : Fits 6 (sign k) x ->
 (first k x=0 /\ second k x=0 <-> forall i,i<6 -> x i=Z.of_nat k).
Proof.
 intro H. pose proof (proj1 (proj2 H) 0 ltac:(lia)) as A.
 pose proof (proj1 (proj2 H) 1 ltac:(lia)) as B.
 pose proof (proj1 (proj2 H) 2 ltac:(lia)) as C.
 unfold sign in A,B,C. unfold first,second.
 split.
 - intros [E F] i I.
   destruct Z.leb eqn:P in E; [discriminate|apply Z.leb_gt in P].
   destruct Z.leb eqn:Q in F; [discriminate|apply Z.leb_gt in Q].
   pose proof (works k k ltac:(lia)) as G.
   assert (T:x 0=ledger k k 0) by (change (x 0=Z.of_nat k);lia).
   rewrite (proj2 (stall_iff _ _ _ _ H G i I) T).
   unfold ledger. destruct (i mod 2 =? 0);lia.
 - intro Y. specialize (Y 0 ltac:(lia)).
   split; destruct Z.leb eqn:T; [apply Z.leb_le in T| |apply Z.leb_le in T|]; lia.
Qed.
