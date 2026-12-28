From Stdlib Require Import List NArith Bool PeanoNat Lia Permutation.
Import ListNotations.
Open Scope nat_scope.
Require Import WireFrame.
Definition exchanges : list Seq:= [[1;0;2;3];[2;1;0;3];[3;1;2;0];[0;2;1;3];[0;3;2;1];[0;1;3;2];[1;0;3;2];[2;3;0;1];[3;2;1;0]].

Definition balanced (s:Seq):=forallb (fun j=>seen s j=?5) (seq 0 4).
Definition masks:=filter balanced (picks 11 (seq 0 16)).
Definition collision (s p:Seq) := perm (map (rowcode p) s) s &&
    existsb (fun m=>negb (rowcode p m=?m)) s.
Theorem symmetry_law :
  length masks=64 /\ forallb (fun s=>existsb (collision s) exchanges) masks=true.
Proof. vm_compute. split;reflexivity. Qed.

Lemma same_weights (u v:Seq) (j:nat) (h:Permutation u v):seen u j=seen v j.
Proof.
 unfold seen. induction h as [|x l l' h ih|x y l|l l' l'' h ih g ig];cbn [filter].
 - reflexivity.
 - destruct (bit x j =? 1);cbn [length];now rewrite ih.
 - destruct (bit x j =? 1),(bit y j =? 1);reflexivity.
 - exact (eq_trans ih ig).
Qed.

Theorem erased_lower (k:nat)(s:Seq) (f:Fits k s)(h:Rigid k s) : 5<=k.
Proof.
 pose proof (named_lower _ _ f) as lo.
 destruct (Nat.leb_spec0 5 k);[assumption|].
 assert (k=4) by lia. subst k.
 destruct f as [l [d [b v]]].
 pose proof (sorted_law s 16 d b) as ht.
 assert (eq:length (trim 16 s)=11) by (rewrite <-(Permutation_length ht);assumption).
 assert (mem:In (trim 16 s) masks).
 { apply filter_In. split.
   - pose proof (enumerates (seq 0 16) (occurs s)) as r. unfold trim in eq. rewrite eq in r. exact r.
   - apply forallb_forall. intros j m. apply in_seq in m. apply Nat.eqb_eq.
     rewrite <-(same_weights _ _ _ ht). apply v. lia. }
 pose proof (proj1 (forallb_forall _ _) (proj2 symmetry_law) _ mem) as g.
 apply existsb_exists in g. destruct g as [p [r o]].
 assert (legal:forallb (fun a=>perm a (seq 0 4)) exchanges=true) by (vm_compute;reflexivity).
 pose proof (proj1 (forallb_forall _ _) legal p r) as pp. apply perm_law in pp.
 apply andb_true_iff in o. destruct o as [e i]. apply perm_law in e.
 assert (pm:Permutation (map (rowcode p) s) s).
 { eapply Permutation_trans; [apply Permutation_map;exact ht|]. exact (Permutation_trans e (Permutation_sym ht)). }
 apply existsb_exists in i. destruct i as [m [q z]].
 apply negb_true_iff in z. apply Nat.eqb_neq in z. exfalso. apply z. apply h;[assumption|assumption|].
 exact (Permutation_in _ (Permutation_sym ht) q).
Qed.
