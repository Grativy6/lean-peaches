(* The same comparison pays for the two neighbors, every sign, and
   the 125-entry test. Keep all large counts in binary after casting. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
Require Import ResidueRow AllExponents LabelProgram TurnsScreen PolynomialRows PrimeLabel.
Import ListNotations.
Local Open Scope Z_scope.
Definition amount n k := Z.of_nat (R.ways n k).

Lemma entry n j d (h:(Z.of_nat (S j)|d)) :
    (Z.of_nat n|d*Z.of_nat (F.bin n (S j))).
Proof.
  destruct n as [|n].
  - rewrite F.out by lia;rewrite Nat2Z.inj_0,Z.mul_0_r;apply Z.divide_0_r.
  - pose proof (f_equal Z.of_nat (F.count n j)) as eq;rewrite !Nat2Z.inj_mul in eq.
    destruct h as [k ->];rewrite <- Z.mul_assoc,eq;apply Z.divide_mul_r,Z.divide_factor_l.
Qed.
Lemma common j (u:(1<=j<=16)%nat) : (Z.of_nat j|720720).
Proof.
  change (Z.of_nat j|LabelProgram.base). rewrite <- (proj1 exactPeriods),<-AllExponents.cast_div.
  apply R.all_divide;assumption.
Qed.
Lemma base_case n k (size:(k<=16)%nat) :
  (Z.of_nat n|720720*(amount n k-1)).
Proof.
  induction k as [|k ih].
  - change (Z.of_nat n|0);apply Z.divide_0_r.
  - unfold amount;cbn [R.ways];rewrite Nat2Z.inj_add.
    replace (720720*(Z.of_nat (R.ways n k)+Z.of_nat (F.bin n (S k))-1))
      with (720720*(amount n k-1)+720720*Z.of_nat (F.bin n (S k))) by (unfold amount;ring).
    apply Z.divide_add_r;[apply ih;lia|apply entry,common;lia].
Qed.
Lemma zero k : amount 0 k=1.
Proof.
  unfold amount;induction k;[reflexivity|].
  cbn [R.ways];rewrite F.out,Nat.add_0_r by lia;exact IHk.
Qed.
Lemma shift n m k (size:(k<=16)%nat) :
  (Z.of_nat n|720720*(amount (m+n)%nat k-amount m k)).
Proof.
  revert k size;induction m as [|m ih];intros k size.
  - rewrite Nat.add_0_l,zero;now apply base_case.
  - destruct k;[change (Z.of_nat n|0);apply Z.divide_0_r|].
    rewrite Nat.add_succ_l. unfold amount. rewrite !R.legal,!Nat2Z.inj_add.
    replace (720720 * (Z.of_nat (R.ways (m+n) k) + Z.of_nat (R.ways (m+n) (S k)) -
        (Z.of_nat (R.ways m k) + Z.of_nat (R.ways m (S k)))))
     with (720720*(amount (m+n)%nat k-amount m k)+720720*(amount (m+n)%nat (S k)-amount m (S k)))
     by (unfold amount;ring).
    apply Z.divide_add_r;apply ih;lia.
Qed.

Lemma upper n k (size:(k<=8)%nat) :
    (Z.of_nat (S n)|1680*(amount n (k*2)%nat-1)).
Proof.
  induction k as [|k ih];[change (Z.of_nat (S n)|0);apply Z.divide_0_r|].
  rewrite Nat.mul_succ_l. unfold amount;rewrite R.pair_step,Nat2Z.inj_add.
  replace (1680*(Z.of_nat (R.ways n (k*2))+Z.of_nat (F.bin (S n) (k*2+2))-1))
    with (1680*(amount n (k*2)%nat-1)+1680*Z.of_nat (F.bin (S n) (k*2+2)))
    by (unfold amount;ring).
  apply Z.divide_add_r;[apply ih;lia|].
  replace (k*2+2)%nat with (S (S (k*2))) by lia. apply entry.
  assert (test:forallb (fun j=>1680 mod (Z.of_nat (S (S (j*2)))) =? 0) (seq 0 8)=true)
    by (vm_compute;reflexivity).
  rewrite forallb_forall in test;specialize (test k ltac:(apply in_seq;lia)).
  apply Z.mod_divide;[lia|now apply Z.eqb_eq].
Qed.

Lemma count_power n b (eq:(R.ways n 16=2^b)%nat) :
    amount n 16=2^Z.of_nat b.
Proof. unfold amount;rewrite eq,Nat2Z.inj_pow;reflexivity. Qed.

Lemma on_label n j (low:(j<=16)%nat) (past:(j<=n)%nat) :
    (Z.of_nat n-Z.of_nat j|720720*(amount n 16-2^Z.of_nat j)).
Proof.
  pose proof (shift (n-j)%nat j 16 ltac:(lia)) as h.
  replace (j+(n-j))%nat with n in h by lia.
  rewrite Nat2Z.inj_sub in h by lia.
  unfold amount in h;rewrite (saturated j 16 low),Nat2Z.inj_pow in h;exact h.
Qed.

Definition sample z := poly 16 z / fact 16.
Lemma sample_eq n : sample (Z.of_nat n)=amount n 16.
Proof.
  unfold sample,amount;rewrite poly_eq,Z.mul_comm,Z.div_mul;[reflexivity|vm_compute;discriminate].
Qed.

Lemma congruent n m (part:(125|Z.of_nat n-Z.of_nat m)) (le:(m<=n)%nat) :
    amount n 16 mod 25=amount m 16 mod 25.
Proof.
  pose proof (shift (n-m)%nat m 16 ltac:(lia)) as h.
  rewrite Nat2Z.inj_sub in h by lia;replace (m+(n-m))%nat with n in h by lia.
  pose proof (Z.divide_trans _ _ _ part h) as q.
  assert (d:(25|amount n 16-amount m 16)).
  { apply (Z.gauss 25 144144);[|reflexivity].
    apply (proj1 (Z.mul_divide_cancel_l _ _ 5 ltac:(lia))).
    rewrite Z.mul_assoc;exact q. }
  destruct d as [w e]. replace (amount n 16) with (amount m 16+w*25) by lia.
  apply Z_mod_plus_full.
Qed.

Lemma survivors z (low:0<=z<125) (h:sample z mod 25=4) :
   z mod 25=2 \/ z mod 25=6 \/ z mod 25=10.
Proof.
  assert (ok:forallb (fun i=>let x:=Z.of_nat i in
    implb (sample x mod 25 =? 4) ((x mod 25 =?2) || (x mod 25 =?6) || (x mod 25 =?10)))
    (seq 0 125)=true) by (vm_compute;reflexivity).
  rewrite forallb_forall in ok;specialize (ok (Z.to_nat z) ltac:(apply in_seq;lia)).
  cbv zeta in ok;rewrite Z2Nat.id,h,Z.eqb_refl in ok by lia.
  cbn [implb] in ok;rewrite !Bool.orb_true_iff,!Z.eqb_eq in ok;tauto.
Qed.

Theorem three_residues n b (eq:(R.ways n 16=2^b)%nat) (label:Z.of_nat b mod full=2) :
    Z.of_nat n mod 25=2 \/ Z.of_nat n mod 25=6 \/ Z.of_nat n mod 25=10.
Proof.
  assert (old:Z.of_nat b mod 20=2).
  { pose proof (Z.div_mod (Z.of_nat b) full ltac:(unfold full;lia)) as h.
    rewrite label in h. assert (div:(20|full)) by (apply Z.mod_divide;[lia|vm_compute;reflexivity]).
    destruct div as [w t].
    replace (Z.of_nat b) with (2+(w*(Z.of_nat b/full))*20) at 1 by nia;rewrite Z_mod_plus_full;reflexivity. }
  assert (power:amount n 16 mod 25=4).
  { rewrite (count_power n b eq),(shifted 25 20 _ ltac:(lia) ltac:(lia)
      (Nat2Z.is_nonneg b) ltac:(vm_compute;reflexivity)),old;reflexivity. }
  pose proof (Z.mod_pos_bound (Z.of_nat n) 125 ltac:(lia)) as h.
  set (x:=Z.of_nat n mod 125) in *.
  assert (part:(125|Z.of_nat n-x)).
  { unfold x. rewrite Z.mod_eq by lia. exists (Z.of_nat n/125);ring. }
  assert (le:x<=Z.of_nat n) by (unfold x;apply Z.mod_le;lia).
  assert (s:sample x mod 25=4).
  { replace x with (Z.of_nat (Z.to_nat x)) by lia.
    rewrite sample_eq,<- (congruent n (Z.to_nat x) ltac:(rewrite Z2Nat.id by lia;assumption) ltac:(lia));exact power. }
  destruct part as [y e].
  replace (Z.of_nat n mod 25) with (x mod 25) by
    (replace (Z.of_nat n) with (x+(y*5)*25) at 1 by lia;rewrite Z_mod_plus_full;reflexivity).
  exact (survivors x h s).
Qed.
