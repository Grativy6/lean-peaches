From Stdlib Require Import List NArith Bool PeanoNat Lia Permutation.
Import ListNotations.
Open Scope nat_scope.
Require Import WireFrame FourRows Layouts.
Open Scope nat_scope.
Definition four : list N := [1547;659;1315;789]%N.
Definition five : list N := [1547;659;1171;1293;1109]%N.
Definition eleven : list N := [1561;661;1557;1603;1574;1558;1109;1571;1606;707;1573]%N.

Definition entry (m:N)(i:nat) := if N.testbit m (N.of_nat i) then 1 else 0.
Definition signatures (r:list N):=map (fun i=>fold_right (fun m v=>entry m i +2*v) 0 r) (seq 0 11).
Definition counts (r:list N):=map (fun i=>length(filter (fun m=>N.testbit m (N.of_nat i)) r)) (seq 0 11).
Definition roster (r:list N):=NoDup r /\ forall m, In m r -> In m Layouts.winners.
Definition Indexed (r:list N):=roster r /\ Fits (length r) (signatures r).
Definition Scrambled (r:list N):=Indexed r /\ Rigid (length r) (signatures r).
Definition Counted (r:list N):=roster r /\ Tallies (length r) (counts r).
Fixpoint separate (s:Seq) :=
 match s with
 | []=>true
 | a::q=>negb (occurs q a) && separate q
 end.
Lemma distinct_check (s:Seq) (h:separate s=true) : NoDup s.
Proof.
 induction s as [|a q ih];[constructor|].
 cbn [separate] in h. apply andb_true_iff in h. destruct h as [u v].
 constructor;[rewrite <-present;apply negb_true_iff in u;congruence | now apply ih].
Qed.
Theorem fit_check (k:nat)(s:Seq) (e:length s=11 /\ separate s=true /\
   forallb (fun m=>m<?2^k) s=true /\ forallb (fun j=>seen s j=?5) (seq 0 k)=true) : Fits k s.
Proof.
 destruct e as [a [b [c d]]]. unfold Fits. split;[exact a|]. split;[now apply distinct_check|].
 split.
 - intros m h. apply Nat.ltb_lt. exact (proj1 (forallb_forall _ _) c m h).
 - intros j h. apply Nat.eqb_eq. apply (proj1 (forallb_forall _ _) d j). apply in_seq. lia.
Qed.
Theorem tally_check (k:nat)(s:Seq) (e:length s=11 /\ separate s=true /\
   forallb (fun m=>m<?k+1) s=true /\ list_sum s=5*k) : Tallies k s.
Proof.
 destruct e as [a [b [c d]]]. unfold Tallies. split;[exact a|]. split;[now apply distinct_check|].
 split;[intros m h;apply Nat.ltb_lt;exact (proj1 (forallb_forall _ _) c m h)|exact d].
Qed.
Theorem roster_check (r:list N) (e:Layouts.unique r=true /\
    forallb (fun m=>existsb (N.eqb m) Layouts.winners) r=true) : roster r.
Proof.
 destruct e as [h v]. split;[now apply Layouts.unique_law|].
 intros m g. pose proof (proj1 (forallb_forall _ _) v m g) as u.
 apply existsb_exists in u. destruct u as [t [a b]]. apply N.eqb_eq in b. now subst.
Qed.
Theorem rigid_check (k:nat)(s:Seq)
   (e:forallb (fun p=>negb (collision s p)) (orders k (seq 0 k))=true) : Rigid k s.
Proof.
 intros p legal maps m hm.
 pose proof (enumerates_orders _ _ legal) as order. rewrite (Permutation_length legal),length_seq in order.
 pose proof (proj1 (forallb_forall _ _) e p order) as check.
 apply negb_true_iff in check. unfold collision in check. apply perm_law in maps. rewrite maps in check.
 cbn [andb] in check. destruct (Nat.eqb_spec (rowcode p m) m);[assumption|].
 exfalso. apply Bool.diff_false_true. rewrite <-check at 1. apply existsb_exists.
 exists m. split;[exact hm|]. apply negb_true_iff. now apply Nat.eqb_neq.
Qed.
Theorem named_law : Indexed four.
Proof.
 split; [apply roster_check|apply fit_check];vm_compute;repeat split.
Qed.
Theorem shuffle_law : Scrambled five.
Proof.
 split; [split; [apply roster_check|apply fit_check]|apply rigid_check];vm_compute;repeat split.
Qed.
Theorem tally_law : Counted eleven.
Proof. split; [apply roster_check|apply tally_check];vm_compute;repeat split. Qed.
Theorem full_law : counts Layouts.winners=[39;26;31;12;17;11;19;23;13;27;42] /\ Counted Layouts.winners.
Proof.
 split; [vm_compute;reflexivity|]. split; [apply roster_check|apply tally_check];vm_compute;repeat split.
Qed.
Theorem prices_law (b:nat):
   ((exists r, Indexed r /\ length r<=b) <-> 4<=b) /\
   ((exists r, Scrambled r /\ length r<=b) <-> 5<=b) /\
   ((exists r, Counted r /\ length r<=b) <-> 11<=b).
Proof.
 split; [|split];split.
 - intros [r [[_ h] v]]. pose proof (named_lower _ _ h). lia.
 - intro u. exists four. exact (conj named_law u).
 - intros [r [[[_ h] w] v]]. pose proof (erased_lower _ _ h w). lia.
 - intro u. exists five. exact (conj shuffle_law u).
 - intros [r [[_ h] v]]. pose proof (counts_lower _ _ h). lia.
 - intro u. exists eleven. exact (conj tally_law u).
Qed.
