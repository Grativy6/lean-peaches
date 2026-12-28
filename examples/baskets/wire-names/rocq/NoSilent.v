From Stdlib Require Import List NArith Bool PeanoNat Lia Permutation.
Import ListNotations.
Open Scope nat_scope.
Require Import WireFrame FourRows FindPins.
Definition bright : list N := [1547;405;1318;710]%N.
Definition clearFive : list N := [1547;659;1299;1109;677]%N.
Definition fourteen : list N := [1561;1317;661;1557;405;1603;1574;1558;1571;659;1293;677;1555;1669]%N.

Theorem least_sum (s:Seq)(n:NoDup s)(len:length s=11)
    (upper:forall m,In m s->m<14)(live:~ In 0 s):66<=list_sum s.
Proof.
 pose proof (sorted_law s 14 n upper) as p.
 pose proof (enumerates (seq 0 14) (occurs s)) as m.
 fold (trim 14 s) in m. rewrite <-(Permutation_length p),len in m.
 assert (small:forallb (fun t=>occurs t 0 || (66<=?list_sum t)) (picks 11 (seq 0 14))=true) by
   (vm_compute;reflexivity).
 pose proof (proj1 (forallb_forall _ _) small _ m) as v.
 apply orb_true_iff in v. destruct v as [z|w].
 - apply present in z. exfalso. apply live. exact (Permutation_in _ (Permutation_sym p) z).
 - rewrite (sum_perm _ _ p). now apply Nat.leb_le.
Qed.
Theorem minimum_law (k:nat)(s:Seq)(h:Tallies k s) (live:~In 0 s) : 14<=k.
Proof.
 destruct (Nat.leb_spec0 14 k);[assumption|].
 destruct h as [l [nd [u b]]].
 assert (g:forall m, In m s->m<14) by (intros m p;specialize(u m p);lia).
 pose proof (least_sum s nd l g live). lia.
Qed.
Theorem bright_law : Indexed bright /\ ~In 0 (signatures bright).
Proof.
 split;[split;[apply roster_check|apply fit_check];vm_compute;repeat split|].
 rewrite <-present. vm_compute. discriminate.
Qed.
Theorem clear_law : Scrambled clearFive /\ ~In 0 (signatures clearFive).
Proof.
 split; [split; [split; [apply roster_check|apply fit_check]|apply rigid_check];vm_compute;repeat split|].
 rewrite <-present. vm_compute. discriminate.
Qed.
Theorem fourteen_law : Counted fourteen /\ ~In 0 (counts fourteen).
Proof.
 split;[split;[apply roster_check|apply tally_check];vm_compute;repeat split|].
 rewrite <-present. vm_compute. discriminate.
Qed.
Theorem prices_law (b:nat):
   ((exists r, (Indexed r /\ ~In 0 (signatures r)) /\ length r<=b) <-> 4<=b) /\
   ((exists r, (Scrambled r /\ ~In 0 (signatures r)) /\ length r<=b) <-> 5<=b) /\
   ((exists r, (Counted r /\ ~In 0 (counts r)) /\ length r<=b) <-> 14<=b).
Proof.
 split; [|split];split.
 - intros [r [[[_ h] _] v]]. pose proof (named_lower _ _ h). lia.
 - intro u. exists bright. exact (conj bright_law u).
 - intros [r [[[[_ h] w] _] v]]. pose proof (erased_lower _ _ h w). lia.
 - intro u. exists clearFive. exact (conj clear_law u).
 - intros [r [[[_ h] q] v]]. pose proof (minimum_law _ _ h q). lia.
 - intro u. exists fourteen. exact (conj fourteen_law u).
Qed.
