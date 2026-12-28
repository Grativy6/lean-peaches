From Stdlib Require Import List NArith Bool PeanoNat Lia Permutation.
Import ListNotations.
Open Scope nat_scope.

Require Import WireFrame FourRows Layouts FindPins NoSilent.
Open Scope nat_scope.
Definition bits (r:list N) (i:nat) :=fold_right (fun m v=>entry m i+2*v) 0 r.
Definition howMany (m:N) :=length (filter (fun i=>N.testbit m (N.of_nat i)) (seq 0 11)).
Definition amount (r:list N)(i:nat) :=length(filter (fun m=>N.testbit m (N.of_nat i)) r).
Theorem five_each (m:N) (h:In m Layouts.winners) : howMany m=5.
Proof.
 assert (e:forallb (fun x=>howMany x=?5) Layouts.winners=true) by (vm_compute;reflexivity).
 apply Nat.eqb_eq. exact (proj1 (forallb_forall _ _) e m h).
Qed.
Lemma entry_law (m:N)(i:nat):entry m i<2.
Proof. unfold entry. destruct (N.testbit _ _);lia. Qed.
Theorem finite_law (r:list N)(i:nat):bits r i<2^length r.
Proof.
 induction r as [|m r ih];[apply Nat.lt_0_1|].
 change (entry m i+2*bits r i<2^S(length r)).
 rewrite Nat.pow_succ_r by lia. pose proof (entry_law m i). lia.
Qed.
Theorem head_law (m:N) (i v:nat) : bit (entry m i+2*v) 0=entry m i.
Proof.
 unfold bit. rewrite Nat.pow_0_r,Nat.div_1_r,Nat.mul_comm,Nat.Div0.mod_add.
 apply Nat.mod_small. apply entry_law.
Qed.
Theorem tail_law (m:N) (i v j:nat) : bit (entry m i+2*v) (S j)=bit v j.
Proof.
 unfold bit. rewrite Nat.pow_succ_r by lia. rewrite <-Nat.Div0.div_div.
 rewrite (Nat.mul_comm 2 v),Nat.div_add by lia. rewrite (Nat.div_small _ _ (entry_law m i)). reflexivity.
Qed.
Lemma convert (q:Seq) (r:list N) (j:nat):
    seen (map (bits r) q) j =
      length (filter (fun i=>bit (bits r i) j=?1) q).
Proof.
 unfold seen. induction q as [|i q ih];[reflexivity|].
 cbn [map filter]. destruct (bit (bits r i) j=?1);cbn [length];now rewrite ih.
Qed.
Theorem weight_law (r:list N) (h:forall m, In m r->In m Layouts.winners)
 (j:nat)(a:j<length r):seen (signatures r) j=5.
Proof.
 revert j a. induction r as [|m r ih];intros j a;[cbn in a;lia|].
 change (seen (map (bits (m::r)) (seq 0 11)) j=5).
 rewrite convert. destruct j as [|j].
 - rewrite (filter_ext_in _ (fun i=>N.testbit m (N.of_nat i))).
   + apply five_each. apply h. now left.
   + intros i t. change ((bit (entry m i+2*bits r i) 0=?1)=N.testbit m (N.of_nat i)).
     rewrite head_law. unfold entry. destruct (N.testbit _ _);reflexivity.
 - rewrite (filter_ext_in _ (fun i=>bit (bits r i) j=?1)).
   + rewrite <-convert. apply ih;[intros n t;apply h;now right|cbn [length] in a;lia].
   + intros i t. change ((bit (entry m i+2*bits r i) (S j)=?1)=(bit (bits r i) j=?1)).
     now rewrite tail_law.
Qed.
Theorem totals (q:Seq)(r:list N)(m:N) :
    list_sum (map (amount (m::r)) q) =
    length (filter (fun i=>N.testbit m (N.of_nat i)) q) + list_sum (map (amount r) q).
Proof.
 induction q as [|i q ih];[reflexivity|].
 change (amount (m::r) i + list_sum (map (amount (m::r)) q) =
    length (filter (fun j=>N.testbit m (N.of_nat j)) (i::q)) + (amount r i+ list_sum (map (amount r) q))).
 rewrite ih. unfold amount.
 cbn [filter]. destruct (N.testbit m (N.of_nat i));cbn [length];lia.
Qed.
Theorem sum_law (r:list N)(h:forall m,In m r->In m Layouts.winners):list_sum (counts r)=5*length r.
Proof.
 induction r as [|m r ih];[reflexivity|].
 change (list_sum (map (amount (m::r)) (seq 0 11)) = 5*S(length r)).
 rewrite totals. specialize (ih (fun z u=>h z (or_intror u))).
 fold (howMany m). change (howMany m + list_sum (counts r)=5*S(length r)).
 rewrite ih,(five_each m (h m (or_introl eq_refl))). lia.
Qed.
Theorem exact_inputs (r:list N) (h:roster r) :
   (Indexed r <-> NoDup (signatures r)) /\
   (Scrambled r <-> NoDup (signatures r) /\ Rigid (length r) (signatures r)) /\
   (Counted r <-> NoDup (counts r)).
Proof.
 assert (e:Indexed r <-> NoDup (signatures r)).
 { split; [intros [_ [_ [w _]]];exact w|].
   intro w. split;[exact h|]. unfold Fits.
   split;[unfold signatures;rewrite length_map,length_seq;reflexivity|].
   split;[assumption|]. split;[|apply weight_law;exact (proj2 h)].
   intros m t. apply in_map_iff in t. destruct t as [i [<- _]]. apply finite_law. }
 split;[assumption|]. split;[unfold Scrambled;now rewrite e|].
 split;[intros [_ [_ [w _]]];exact w|].
 intro w. split;[exact h|]. unfold Tallies.
 split;[unfold counts;rewrite length_map,length_seq;reflexivity|].
 split;[assumption|]. split;[|apply sum_law;exact (proj2 h)].
 intros m t. apply in_map_iff in t. destruct t as [i [<- _]].
 pose proof (filter_length_le (fun m=>N.testbit m (N.of_nat i)) r). lia.
Qed.
