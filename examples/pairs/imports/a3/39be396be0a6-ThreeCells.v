From Stdlib Require Import List Bool Arith PeanoNat ZArith Lia.
Require Import PolynomialRows Pinch Gate Inspect.
Require RowScale OddArithmetic ShortPrice RivalBound CertifiedRows.
Open Scope Z_scope.

Definition later k n := RowScale.hit n k /\ n<>(2*k+1)%nat.
Definition dropped k := forall n,later k n->Nat.divide (S n) (RowScale.common k/2).

(* A natural divisor of twice L either divides floor(L/2) or retains q.
   q is a power of two dividing L. *)
Lemma split_top k n q u :
  (Z.of_nat q=bits u) -> Nat.divide q (RowScale.common k) ->
  Nat.divide (S n) (RowScale.common k*2) ->
  Nat.divide (S n) (RowScale.common k/2) \/ Nat.divide q (S n).
Proof.
 intros form factor large. destruct large as [b eq]. pose proof (Nat.div_mod b 4 ltac:(lia)).
 pose proof (Nat.mod_upper_bound b 4 ltac:(lia)).
 destruct (Nat.eq_dec (b mod 4) 0) as [four|rest].
 - left. exists (b/4)%nat. symmetry. apply Nat.div_unique_exact;[lia|]. nia.
 - right. apply CertifiedRows.uncast. rewrite form.
   assert (d:(bits u|Z.of_nat (S n)*Z.of_nat b)).
   { rewrite <-form,<-Nat2Z.inj_mul,Nat.mul_comm,<-eq. apply cast_div,Nat.divide_mul_l. auto. }
   destruct (Nat.eq_dec (b mod 4) 2) as [tw|odd].
   + destruct factor as [a f].
     assert (v:RowScale.common k=(S n*(2*(b/4)+1))%nat) by nia.
     apply (cancel_odd u (Z.of_nat (b/4))).
     replace (2*Z.of_nat (b/4)+1) with (Z.of_nat (2*(b/4)+1)) by lia.
     rewrite <- Nat2Z.inj_mul,Nat.mul_comm,<-v,<-form.
     apply cast_div. exists a;auto.
   + rewrite Z.mul_comm in d.
     assert (ob:Z.of_nat b mod 2=1).
     { pose proof (Z.div_mod (Z.of_nat b) 2 ltac:(lia)).
       pose proof (Z.mod_pos_bound (Z.of_nat b) 2 ltac:(lia)). lia. }
     exact (odd_drop _ _ _ ob d).
Qed.

Lemma factor_bound k n q B :
    (0<q /\ q<=k<2*q)%nat -> CertifiedRows.multiple (2*q-1) (Z.of_nat q*B)=true ->
    Nat.divide (S n) (RowScale.common k*2) -> Nat.divide q (S n) ->
    exists x y,0<x /\ 0<=y /\ Z.of_nat (S n)=Z.of_nat q*x /\ 2*B=x*y.
Proof.
 intros room check d qd.
 destruct (CertifiedRows.multiple_ok _ _ check) as [pos m].
 assert (mul:(Z.of_nat (RowScale.common k)|Z.of_nat q*B)).
 { assert (p:Nat.divide (RowScale.common k) (Z.to_nat (Z.of_nat q*B))).
   { apply RowScale.least. intros i a. apply CertifiedRows.uncast. rewrite Z2Nat.id by lia.
     apply m;lia. }
   pose proof (cast_div _ _ p) as h. rewrite Z2Nat.id in h by lia. assumption. }
 pose proof (cast_div _ _ d) as big. rewrite Nat2Z.inj_mul in big.
 pose proof (cast_div _ _ qd) as [x h]. rewrite Z.mul_comm in h.
 assert (dx:(Z.of_nat (S n)|Z.of_nat q*(2*B))).
 { eapply Z.divide_trans; [exact big|]. change (Z.of_nat 2) with 2.
   replace (Z.of_nat q*(2*B)) with (Z.of_nat q*B*2) by ring.
   apply Z.mul_divide_mono_r. exact mul. }
 rewrite h in dx. apply (proj1 (Z.mul_divide_cancel_l _ _ (Z.of_nat q) ltac:(lia))) in dx.
 destruct dx as [y ey]. exists x,y. repeat split;nia.
Qed.

Definition upper q B := CertifiedRows.multiple (2*q-1) (Z.of_nat q*B) && (B mod 2=?1).

Lemma cut q B u : Z.of_nat q=bits u -> upper q B=true ->
  band q B 1 -> band q B 2 -> band q B 3 ->
  forall k,(5<=k)%nat -> (q<=k<2*q)%nat->(exists i,k=(2*i+1)%nat) -> dropped k.
Proof.
 intros form budget a b c k hi range odd n [h late].
 unfold upper in budget. rewrite andb_true_iff,Z.eqb_eq in budget.
 destruct budget as [m parity].
 assert (pos:(0<q)%nat) by (pose proof (positive u);lia).
 pose proof (RivalBound.later k n hi odd h late) as big.
 destruct (split_top k n q u form (RowScale.all_divide k q ltac:(lia)) big) as [done|d];[exact done|exfalso].
 destruct (factor_bound k n q B ltac:(lia) m big d) as [x [y [xp [yp [eq mult]]]]].
 pose proof (Z.div_mod x 4 ltac:(lia)). pose proof (Z.mod_pos_bound x 4 ltac:(lia)).
 assert (ne:x mod 4<>0).
 { intro zero. assert (B=2*(x/4*y)) by nia.
   pose proof (Z.div_mod B 2 ltac:(lia)). lia. }
 assert (v:x mod 4=1 \/ x mod 4=2 \/ x mod 4=3) by lia.
 apply late. assert (lo:0<=x/4) by (apply Z.div_pos;lia).
 destruct v as [v|[v|v]].
 - replace x with (1+4*(x/4)) in eq,mult by lia. exact (a k range odd n _ y lo yp eq mult h).
 - replace x with (2+4*(x/4)) in eq,mult by lia. exact (b k range odd n _ y lo yp eq mult h).
 - replace x with (3+4*(x/4)) in eq,mult by lia. exact (c k range odd n _ y lo yp eq mult h).
Qed.
