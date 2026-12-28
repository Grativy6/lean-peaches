From Stdlib Require Import NArith List Bool Lia PeanoNat Sorting.Permutation.
Require Import Candidates Inspect SmallMessages LocalTalk FourReplies CountPetals WhichQuartet.
Import ListNotations.
Open Scope N_scope.


Local Opaque rows quartets choices identify interview multiplicity.

(* Allow any seating of any minimum quartet in the original geometric model. *)
Definition Solves (u:N) (p:Plan) :=
  forall team,Possible u None team -> forall seats,Permutation seats team ->
    run seats p=identify team.

Theorem seating_law (u:N) (team:list N) (h:Possible u None team) :
   In (identify team) (choices u None) /\ Permutation team (rows (identify team)).
Proof.
  destruct (read_law _ _ _ h) as [i e]. split. exact i.
  apply NoDup_Permutation.
  - exact (proj1 (proj1 (proj1 h))).
  - exact (proj1 (proj1 (proj1 (source_law _ _ _ i)))).
  - exact e.
Qed.
Theorem bridge_law (u:N) (p:Plan) : Solves u p <-> LocalExact u p.
Proof.
  split.
  - intros ok t i xs g.
    pose proof (source_law _ _ _ i) as h.
    destruct (read_law _ _ _ h) as [j e].
    pose proof (proj2 (proj2 (proj2 (proj2 quartets_law))) (identify (rows t)) t
       (proj1 (proj1 (choices_law _ _ _) j)) (proj1 (proj1 (choices_law _ _ _) i))
       (fun x=>iff_sym (e x))) as k.
    exact (eq_trans (ok _ h xs g) k).
  - intros ok team h xs g. destruct (seating_law _ _ h) as [i e].
    exact (ok _ i xs (Permutation_trans g e)).
Qed.
Theorem works_law (u:N) : Solves u (interview u).
Proof. exact (proj2 (bridge_law _ _) (succeeds_law u)). Qed.
Theorem exact_law (u:N) (d:nat) (h:multiplicity u=5%nat) :
   (exists p,Solves u p /\ (depth p<=d)%nat) <-> (4<=d)%nat.
Proof.
  rewrite <- (price_law u d h). split;intros [p [a b]];exists p;split;try exact b.
  - apply bridge_law. exact a.
  - apply bridge_law. exact a.
Qed.
Local Transparent multiplicity quartets.
Theorem all_pools_law (d:nat) :
  (forall u,exists p, Solves u p /\ (depth p<=d)%nat) <-> (4<=d)%nat.
Proof.
  split.
  - intros h. apply (proj1 (exact_law 447 d (ltac:(vm_compute;reflexivity)))). exact (h 447).
  - intros h u. exists (interview u). exact (conj (works_law u) (Nat.le_trans _ _ _ (depth_law u) h)).
Qed.
Local Opaque multiplicity quartets.
Theorem comparison_law (u:N) (h:multiplicity u=5%nat) :
    Fits u None (2^3)%nat /\ ~ (exists p,Solves u p /\ (depth p<=3)%nat) /\
    Solves u (interview u) /\ depth (interview u)=4%nat.
Proof.
  split. apply five_law. exact h. lia.
  split. intros bad. pose proof (proj1 (exact_law u 3 h) bad). lia.
  split. exact (works_law u).
  apply Nat.le_antisymm. exact (depth_law u).
  apply (proj1 (exact_law _ _ h)). exists (interview u). split. apply works_law. lia.
Qed.
