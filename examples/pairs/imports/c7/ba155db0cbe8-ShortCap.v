(* Applying the #082 factor of four to odd k. For large k bound
   lcm(1..k) by the even neighbor and reuse the central binomial step. *)
From Stdlib Require Import Arith Lia.
Require Import OddArithmetic RowScale ShortPrice.
Open Scope nat_scope.

Lemma budget k : 3<=k -> common k*4<=power (2*k-1).
Proof.
  induction k using lt_wf_ind. intro L.
  destruct (le_dec k 8) as [B|B].
  - assert (E:k=3 \/ k=4 \/ k=5 \/ k=6 \/ k=7 \/ k=8) by lia.
    destruct E as [->|[->|[->|[->|[->| ->]]]]];apply Nat.leb_le;vm_compute;reflexivity.
  - pose proof (Nat.div_mod (k+1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (k+1) 2 ltac:(lia)).
    set (a:=(k+1)/2) in *.
    assert (A:5<=a) by lia. specialize (H a ltac:(lia) ltac:(lia)).
    assert (U:common k<=central a*common a).
    { apply Nat.divide_pos_le.
      - apply Nat.mul_pos_pos;[unfold central;apply above;lia|apply pos_common].
      - eapply Nat.divide_trans;[|apply upper_divides].
        apply least. intros i I. apply all_divide;lia. }
    pose proof (save a A) as Q.
    assert (V:central a<=power (a+a-2)).
    { replace (a+a) with (2+(a+a-2)) in Q by lia. rewrite pp in Q.
      change (4*central a<=4*power (a+a-2)) in Q;lia. }
    eapply Nat.le_trans;[|apply (mono ((a+a-2)+(2*a-1)) (2*k-1) ltac:(lia))].
    rewrite pp. replace (common k*4) with (4*common k) by ring.
    eapply Nat.le_trans with (m:=central a*(common a*4));[nia|].
    now apply Nat.mul_le_mono.
Qed.
Definition final k := 2*k-2.
Theorem bounded k n : 3<=k -> Nat.Odd k -> hit n k -> n<2^S (final k).
Proof.
  intros L [m E] H.
  assert (D:Nat.divide (S n) (common k*4)).
  { subst k. apply (limit m 4);[lia|intros;apply Nat.divide_refl|exact H]. }
  pose proof (Nat.divide_pos_le (S n) (common k*4) ltac:(pose proof (pos_common k);lia) D).
  replace (S (final k)) with (2*k-1) by (unfold final;lia).
  apply (Nat.lt_le_trans n (common k*4) _ ltac:(lia) (budget _ L)).
Qed.
