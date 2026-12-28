From Stdlib Require Import Arith ZArith Bool Lia PeanoNat.
Require Import PolynomialRows Pinch.
Open Scope Z_scope.

Definition load b s N t := low s t*partner b s N (low s t).
Definition shuts b s N t := high (b+b) N < load b s N t.
Lemma low_low s u x : (s<=u)%nat -> low s (low u x)=low s x.
Proof.
 intro h. rewrite !lo. apply Z.mod_mod_divide. now apply depth_le.
Qed.
Lemma low_le s u x : (s<=u)%nat -> low s x<=low u x.
Proof.
 intro h. rewrite <- (low_low s u x h). apply bound_low,range_low.
Qed.
Lemma second b s N t :
    partner b s N (low s t)=low s (high b N-t*N).
Proof.
 unfold partner. apply same_low.
 replace (high b N-low s t*low s N-(high b N-t*N)) with
  ((t-low s t)*N+low s t*(N-low s N)) by ring.
 apply Z.divide_add_r;[apply Z.divide_mul_l|apply Z.divide_mul_r];apply keep.
Qed.

Lemma persistent b s u N t : (s<=u)%nat -> shuts b s N t -> shuts b u N t.
Proof.
 intros le h. unfold shuts,load in *. rewrite second in h |- *.
 eapply Z.lt_le_trans;[exact h|].
 apply Z.mul_le_mono_nonneg;first [apply range_low|apply low_le;auto].
Qed.
Lemma first_stop b s N t : (0<s)%nat -> ~shuts b (s-1) N t -> shuts b s N t ->
    forall j,shuts b j N t <-> (s<=j)%nat.
Proof.
 intros pos before after j. split.
 - intro h. destruct (le_dec s j);[assumption|].
   exfalso. apply before. exact (persistent b j (s-1) N t ltac:(lia) h).
 - intro le. exact (persistent b s j N t le after).
Qed.
Lemma tiny s : shuts 3 s 117 3 <-> (2<=s)%nat.
Proof.
 apply first_stop; [lia|unfold shuts,load,partner,low,high;vm_compute;discriminate|
   apply Z.ltb_lt;vm_compute;reflexivity].
Qed.

Lemma inherited b s N t a : (bits s|t-a) ->
    (shuts b s N t <-> shuts b s N a).
Proof. intro v. unfold shuts,load. rewrite (same_low _ _ _ v). tauto. Qed.
Lemma test b s N t a : (s<=b)%nat -> (bits s|t-a) -> 0<=t -> 0<N ->
    shuts b s N a -> ~(1+bits b*t | N).
Proof.
 intros size v pos amount yes [y p].
 assert (yp:0<=y) by (pose proof (positive b);nia).
 assert (fee:shuts b s N t) by (apply (inherited _ _ _ _ _ v);assumption).
 pose proof (pinch b s N (low s t) t y size (range_low s t) pos yp (keep _ _) ltac:(nia)).
 unfold shuts,load in fee. lia.
Qed.
