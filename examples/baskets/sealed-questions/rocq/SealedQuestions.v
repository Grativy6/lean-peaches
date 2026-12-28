From Stdlib Require Import NArith List Bool Lia PeanoNat Sorting.Permutation.
Require Import Candidates Inspect LocalTalk SmallMessages QuestionSheets SixBits CountPetals WhichQuartet AskThePetals CallingOrder.
Import ListNotations.
Open Scope N_scope.


(* Tests are fixed in advance. Each test sees only its designated row. *)
Definition Works (u:N) (sheet:list Query) (read:list bool->Code) :=
  forall team,Possible u None team -> forall seats,Permutation seats team ->
    read (replies sheet seats)=identify team.
Definition Budget (u:N) (d:nat) :=
  exists sheet:list Query,exists read:list bool->Code, (length sheet<=d)%nat /\ Works u sheet read.

Local Opaque rows choices quartets form multiplicity.
Theorem works_law (u:N) : Works u (form u) (SixBits.decode u).
Proof.
  intros team a xs p. destruct (AskThePetals.seating_law _ _ a) as [i g].
  exact (SixBits.succeeds_law _ _ i _ (Permutation_trans p g)).
Qed.
Theorem separates_law (u:N) (qs:list Query) (read:list bool->Code)
    (h:Works u qs read) : Distinct u qs.
Proof.
  assert (key:forall t,In t (choices u None) -> forall xs,Permutation xs (rows t) ->
             read (replies qs xs)=t).
  { intros t i xs p. pose proof (source_law _ _ _ i) as m.
    destruct (read_law _ _ _ m) as [j e].
    pose proof (proj2 (proj2 (proj2 (proj2 quartets_law))) (identify (rows t)) t
      (proj1 (proj1 (choices_law _ _ _) j)) (proj1 (proj1 (choices_law _ _ _) i))
      (fun x=>iff_sym (e x))) as q.
    exact (eq_trans (h _ m _ p) q). }
  intros t s i j xs ys p q e.
  exact (eq_trans (eq_sym (key _ i _ p)) (eq_trans (f_equal read e) (key _ j _ q))).
Qed.

Theorem exact_law (u:N) (d:nat) (h:multiplicity u=5%nat) :
    Budget u d <-> (6<=d)%nat.
Proof.
  split.
  - intros [qs [read [n k]]].
    exact (Nat.le_trans _ _ _ (QuestionSheets.lower_law u h qs (separates_law _ _ _ k)) n).
  - intros j. exists (form u),(SixBits.decode u). split.
    exact (Nat.le_trans _ _ _ (SixBits.length_law u) j). apply SealedQuestions.works_law.
Qed.
Theorem free_law (u:N) (h:multiplicity u=1%nat) : Budget u 0.
Proof.
  exists (form u),(SixBits.decode u). split. rewrite (SixBits.free_law u h). reflexivity.
  apply SealedQuestions.works_law.
Qed.
Local Transparent multiplicity quartets.
Theorem all_pools_law (d:nat) : (forall u,Budget u d) <-> (6<=d)%nat.
Proof.
  split.
  - intros k. apply (proj1 (SealedQuestions.exact_law 447 d (ltac:(vm_compute;reflexivity)))). exact (k 447).
  - intros j u. exists (form u),(SixBits.decode u). split.
    exact (Nat.le_trans _ _ _ (SixBits.length_law u) j). apply SealedQuestions.works_law.
Qed.
Theorem ladder_law (u:N) (d:nat) (h:multiplicity u=5%nat) :
    (WhichQuartet.Fits u None (2^d)%nat <-> (3<=d)%nat) /\
    ((exists p,Solves u p /\ (depth p<=d)%nat) <-> (4<=d)%nat) /\
    (CallingOrder.Fixed u d <-> (5<=d)%nat) /\ (Budget u d <-> (6<=d)%nat).
Proof.
  exact (conj (WhichQuartet.five_law u d h) (conj (AskThePetals.exact_law u d h)
         (conj (CallingOrder.exact_law u d h) (SealedQuestions.exact_law u d h)))).
Qed.
