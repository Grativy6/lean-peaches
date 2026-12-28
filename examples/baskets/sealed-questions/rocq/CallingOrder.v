From Stdlib Require Import NArith List Bool Lia PeanoNat Sorting.Permutation.
Require Import Candidates Inspect SmallMessages LocalTalk ColorCover Panel Barriers Stops FiveCalls WhichQuartet AskThePetals.
Import ListNotations.
Open Scope N_scope.


(* The question can adapt. Only the next seat is fixed across each level. *)
Definition Fixed (u:N) (d:nat) := exists js:list Seat,exists p:Plan,
    (length js<=d)%nat /\ Follows js p /\ Solves u p.

Theorem works_law (u:N) : Follows schedule (calls u) /\ Solves u (calls u).
Proof. exact (conj (follows_law u) (proj2 (bridge_law _ _) (FiveCalls.succeeds_law u))). Qed.

Theorem free_law (u:N) (h:multiplicity u=1%nat) : Fixed u 0.
Proof. exists [],(calls u). exact (conj (Nat.le_refl 0) (conj (FiveCalls.free_law u h) (proj2 (works_law u)))). Qed.

Theorem exact_law (u:N) (d:nat) (h:multiplicity u=5%nat) : Fixed u d <-> (5<=d)%nat.
Proof.
  split.
  - intros [js [p [n [t w]]]]. exact (Nat.le_trans _ _ _ (Stops.lower_law u h p js t (proj1 (bridge_law _ _) w)) n).
  - intros e. exists schedule,(calls u). exact (conj e (works_law u)).
Qed.
Theorem uniform_law (d:nat) :
   (exists js:list Seat,(length js<=d)%nat /\ forall u,exists p,Follows js p /\ Solves u p) <-> (5<=d)%nat.
Proof.
  split.
  - intros [js [n k]]. destruct (k 447) as [p [t w]].
    apply (proj1 (CallingOrder.exact_law 447 d (ltac:(vm_compute;reflexivity)))).
    exists js,p. exact (conj n (conj t w)).
  - intros e. exists schedule. split. exact e. intros u. exists (calls u). apply works_law.
Qed.
Theorem ladder_law (u:N) (d:nat) (h:multiplicity u=5%nat) :
   (WhichQuartet.Fits u None (2^d)%nat <-> (3<=d)%nat) /\
   ((exists p, Solves u p /\ (depth p<=d)%nat) <-> (4<=d)%nat) /\
   (Fixed u d <-> (5<=d)%nat).
Proof. exact (conj (WhichQuartet.five_law u d h)
  (conj (AskThePetals.exact_law u d h) (CallingOrder.exact_law u d h))). Qed.
