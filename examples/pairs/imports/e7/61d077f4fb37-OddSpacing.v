(* Room A. Express the prediction error over signed integers.
   Two steps add one copy of the curvature modulo the next bit. *)
From Stdlib Require Import ZArith PeanoNat Arith Lia.
Require Import PublicCounter ShiftedRow TwinLag.
Open Scope nat_scope.

Definition space m a u := stride m a*(2*u+1).
Definition forecast k n q t := (row n (S k)+Z.of_nat t*step q row n (S k))%Z.
Definition difference k n q t := (row (n+q*t)%nat (S k)-forecast k n q t)%Z.
Definition correction m a k n t := (scale a*Z.of_nat (t/2)*marker m k n)%Z.
Definition fits k n q t d := (unit d|difference k n q t)%Z.

Lemma scale_ok a : scale a=unit (2*a+2).
Proof.
  unfold scale,cost,unit,pow. replace (2*a+2) with (S a+S a) by lia.
  rewrite Nat.pow_add_r,Nat2Z.inj_mul. reflexivity.
Qed.
Lemma modbit_ok a : modbit a=unit (2*a+3).
Proof.
  unfold modbit. rewrite scale_ok. replace (2*a+3) with (S (2*a+2)) by lia. now rewrite unit_step.
Qed.

Lemma drift m a n k t (L:k<2*block m) :
  (modbit a|2*(step (stride m a) row (n+stride m a*t)%nat (S k)-step (stride m a) row n (S k)))%Z.
Proof.
  induction t as [|t [q Q]].
  - rewrite Nat.mul_0_r,Nat.add_0_r,Z.sub_diag,Z.mul_0_r. apply Z.divide_0_r.
  - rewrite Nat.mul_succ_r,Nat.add_assoc.
    destruct (curve_at m a n k t L) as [x X]. unfold curve,step in X,Q|-*.
    exists (q+2*x+marker m k n)%Z. unfold modbit in *. nia.
Qed.

Lemma two_step (P:nat->Prop) : P 0 -> P 1 -> (forall t,P t->P (t+2)) -> forall t,P t.
Proof.
  intros A B H t. assert (R:P t /\ P (S t)).
  { induction t as [|t [I J]];[tauto|]. split;[assumption|].
    replace (S (S t)) with (t+2) by lia. now apply H. } tauto.
Qed.

Theorem direct m a n k t (L:k<2*block m) :
   (modbit a|difference k n (stride m a) t-correction m a k n t)%Z.
Proof.
  induction t using two_step.
  - unfold difference,forecast,correction. rewrite Nat.mul_0_r,Nat.add_0_r.
    exists 0%Z. change (Z.of_nat (0/2)) with 0%Z. change (Z.of_nat 0) with 0%Z. ring.
  - unfold difference,forecast,correction,step. rewrite Nat.mul_1_r.
    exists 0%Z. change (Z.of_nat (1/2)) with 0%Z. change (Z.of_nat 1) with 1%Z. ring.
  - destruct IHt as [z D],(drift m a n k t L) as [q Q],(curve_at m a n k t L) as [x X].
    exists (z+q+x)%Z. unfold difference,forecast,correction,curve,step in *.
    replace ((t+2)/2) with (t/2+1) by (apply Nat.div_unique with (r:=t mod 2);
      [apply Nat.mod_upper_bound;lia|pose proof (Nat.div_mod t 2 ltac:(lia));lia]).
    replace (n+stride m a*(t+2)) with (n+stride m a*t+stride m a+stride m a)
      by (rewrite Nat.mul_add_distr_l;lia).
    rewrite !Nat2Z.inj_add. change (Z.of_nat 2) with 2%Z. change (Z.of_nat 1) with 1%Z. nia.
Qed.

Theorem odd_stride m a n k t u (L:k<2*block m) :
  (unit (2*a+3)|difference k n (space m a u) t - correction m a k n t)%Z.
Proof.
  rewrite <-modbit_ok.
  destruct (direct m a n k ((2*u+1)*t) L) as [x X],(direct m a n k (2*u+1) L) as [y Y].
  exists (x-Z.of_nat t*y)%Z.
  unfold difference,forecast,correction,step,space in *.
  replace ((2*u+1)*t/2) with (u*t+t/2) in X.
  2:{ apply Nat.div_unique with (r:=t mod 2).
    - apply Nat.mod_upper_bound;lia.
    - pose proof (Nat.div_mod t 2 ltac:(lia)). nia. }
  replace ((2*u+1)/2) with u in Y by (apply Nat.div_unique with (r:=1);lia).
  rewrite Nat.mul_assoc in X.
  rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Nat2Z.inj_mul in X.
  rewrite Z.mul_sub_distr_r, <-(Z.mul_assoc (Z.of_nat t) y),<-X,<-Y. ring.
Qed.

Lemma shrink a b (L:a<=b) : (unit a | unit b)%Z.
Proof.
  destruct (OddArithmetic.big_dvd a b L) as [x X]. unfold unit.
  change (pow b=x*pow a) in X. rewrite X,Nat2Z.inj_mul. exists (Z.of_nat x);reflexivity.
Qed.

Theorem guaranteed m a n k t u b (L:k<2*block m) (B:b<=2*a+2) :
  fits k n (space m a u) t b.
Proof.
  unfold fits. pose proof (odd_stride m a n k t u L) as E.
  replace (difference k n (space m a u) t) with
    (difference k n (space m a u) t-correction m a k n t + correction m a k n t)%Z by ring.
  apply Z.divide_add_r.
  - eapply Z.divide_trans;[|exact E]. apply shrink;lia.
  - unfold correction. rewrite scale_ok. apply Z.divide_mul_l,Z.divide_mul_l. now apply shrink.
Qed.

Lemma split_mod x t : (2|Z.of_nat (t/2)*x)%Z <-> t mod 4<2 \/ (x mod 2=0)%Z.
Proof.
  rewrite <- Z.mod_divide,Z.mul_mod by lia.
  replace (Z.of_nat (t/2) mod 2)%Z with (Z.of_nat ((t/2) mod 2)) by (rewrite Nat2Z.inj_mod;reflexivity).
  pose proof (Nat.Div0.mod_mul_r t 2 2) as M. change (2*2) with 4 in M.
  pose proof (Nat.mod_upper_bound t 2 ltac:(lia)).
  pose proof (Nat.mod_upper_bound (t/2) 2 ltac:(lia)).
  destruct (Nat.eq_dec ((t/2) mod 2) 0).
  - rewrite e. split;[intros;left;lia|intros;reflexivity].
  - replace (t/2 mod 2) with 1 by lia.
    change (Z.of_nat 1) with 1%Z. rewrite Z.mul_1_l,Z.mod_mod by lia. lia.
Qed.

Theorem same_iff m a n k t u (L:k<2*block m) :
   fits k n (space m a u) t (2*a+3) <-> t mod 4<2 \/ (marker m k n mod 2=0)%Z.
Proof.
  unfold fits. rewrite <- (split_mod (marker m k n) t).
  pose proof (odd_stride m a n k t u L) as E.
  assert (P:(0<scale a)%Z) by (rewrite scale_ok;apply positive).
  assert (C:(unit (2*a+3) | difference k n (space m a u) t)%Z <->
            (unit (2*a+3) | correction m a k n t)%Z).
  { split;intro D.
    - replace (correction m a k n t) with (difference k n (space m a u) t-
        (difference k n (space m a u) t-correction m a k n t))%Z by ring.
      now apply Z.divide_sub_r.
    - replace (difference k n (space m a u) t) with (difference k n (space m a u) t-
        correction m a k n t+correction m a k n t)%Z by ring.
      now apply Z.divide_add_r. }
  rewrite C,<-modbit_ok. unfold correction,modbit.
  split;intros [z Z];exists z.
  - apply (proj1 (Z.mul_cancel_l _ _ (scale a) ltac:(lia))).
    nia.
  - rewrite <-Z.mul_assoc,Z. ring.
Qed.
