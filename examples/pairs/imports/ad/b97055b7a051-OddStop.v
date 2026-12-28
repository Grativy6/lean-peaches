(* Match the exact bound in Gen 1 OddRows, using Room B's stronger LCM theorem.
   Only a denominator with k+1 a power of two can need the extra factor four. *)
From Stdlib Require Import Arith Lia ZArith.
Require Import OddArithmetic RowScale.
Require SplitRows.

Fixpoint oddLCM m :=
  match m with 0=>1 | S j=>Nat.lcm (oddLCM j) (2*j+3) end.
Fixpoint denom m :=
  match m with 0=>1 | S j=>(2*j+3)*denom j end.
Fixpoint total m :=
  match m with 0=>1 | S j=>(2*j+3)*total j+denom j end.
Definition trailing m := SplitRows.depth (Z.of_nat (total m)).
Definition cap m := oddLCM m * power (Nat.log2 (2*m)+trailing m).

Lemma contains j m : j<=m -> Nat.divide (2*j+1) (oddLCM m).
Proof.
  induction m as [|m ih];intro L.
  - replace (2*j+1) with 1 by lia. apply Nat.divide_1_l.
  - cbn [oddLCM]. destruct (Nat.eq_dec j (S m)).
    + replace (2*j+1) with (2*m+3) by lia. apply Nat.divide_lcm_r.
    + eapply Nat.divide_trans;[apply ih;lia|apply Nat.divide_lcm_l].
Qed.

Lemma enough m : 0<m ->
  Nat.divide (common (2*m+1)) (oddLCM m * power (Nat.log2 (2*m))).
Proof.
  intro P. apply least. intros i [I L].
  destruct (twos i I) as (u&j&E).
  assert (J:j<=m) by (pose proof (p_pos u);nia).
  assert (U:u<=Nat.log2 (2*m)).
  { apply (proj1 (Nat.log2_le_pow2 (2*m) u ltac:(lia))).
    destruct u as [|u];[change (1<=2*m);lia|]. rewrite du in E.
    change (power (S u)<=2*m). rewrite du. nia. }
  rewrite E,Nat.mul_comm. destruct (contains _ _ J) as [a A],(big_dvd _ _ U) as [b B].
  exists (a*b). rewrite A,B. ring.
Qed.

Lemma total_pos m : 0<total m.
Proof. induction m;cbn [total];nia. Qed.
Lemma paired j : Nat.divide 4 (total (2*j+1)).
Proof.
  induction j as [|j [q Q]];[exists 1;reflexivity|].
  replace (2*S j+1) with (S (S (2*j+1))) by lia.
  set (m:=2*j+1) in *. cbn [total denom].
  exists ((2*S m+3)*(2*m+3)*q+(m+2)*denom m). rewrite Q. ring.
Qed.

Lemma odd_depth m : Nat.divide 4 (total m) -> 2<=trailing m.
Proof.
  intros [q Q]. unfold trailing. pose proof (total_pos m).
  destruct (SplitRows.extract (Z.of_nat (total m)) ltac:(lia)) as [r R].
  destruct (SplitRows.depth (Z.of_nat (total m))) as [|[|v]];try lia.
  - change (Z.of_nat (total m)=1*(2*r+1))%Z in R. lia.
  - change (Z.of_nat (total m)=2*(2*r+1))%Z in R. lia.
Qed.

Lemma surcharge m : 0<m -> exception (2*m+1) -> Nat.divide 4 (power (trailing m)).
Proof.
  intros P [d D]. destruct d as [|[|d]].
  - change (S (2*m+1)=1) in D. lia.
  - change (S (2*m+1)=2) in D. lia.
  - apply (big_dvd 2). apply odd_depth. rewrite !du in D.
    replace m with (2*(power d-1)+1) by lia. apply paired.
Qed.

Theorem covered m n (P:0<m) (H:hit n (2*m+1)) : Nat.divide (S n) (cap m).
Proof.
  pose proof (limit m (power (trailing m)) P (surcharge m P) n H) as Q.
  eapply Nat.divide_trans;[exact Q|]. unfold cap. rewrite pp,Nat.mul_assoc.
  apply Nat.mul_divide_mono_r. now apply enough.
Qed.

Lemma cap_pos m : 0<cap m.
Proof.
  unfold cap. apply Nat.mul_pos_pos;[|apply p_pos]. induction m as [|m I];[cbn;lia|].
  cbn [oddLCM]. destruct (Nat.eq_dec (Nat.lcm (oddLCM m) (2*m+3)) 0) as [D|D];[|lia].
  apply Nat.lcm_eq_0 in D. lia.
Qed.
