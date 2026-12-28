From Stdlib Require Import ZArith Arith List Lia Bool.
Require Import ResidueRow LiftLabels LabelProgram AllExponents CycleCertificate PrimeLabel
    IntegerShifts OddDescent OneFactor NeighborData FarRow SightLine GateList.
Import ListNotations.
Local Open Scope Z_scope.

Lemma candidate a c s r (low:(1<=a<=3)%nat) (pos:0<c) (dv:(c|cap a)) (eq:stamp s r c) :
  In c (options a s r).
Proof.
  pose proof (gcd_positive c (16*6435) ltac:(lia)).
  unfold options;apply in_map_iff;exists (c/Z.gcd c (16*6435)).
  split;[|exact (lift_candidate a c low pos dv)].
  unfold stamp in eq;rewrite <-eq;symmetry;apply Z.div_exact;
    [lia|apply Z.mod_divide;[lia|apply Z.gcd_divide_l]].
Qed.
Lemma stamp_passes s r c (ok:stamp s r c) : admits s r c=true.
Proof. unfold admits;apply Z.eqb_eq;exact ok. Qed.

Lemma reduced a p s r c d (lo:(1<=a<=3)%nat) (data:pair a p s r c d)
    (test:reject a s r=true) : (Z.of_nat p|full*forbidden a).
Proof.
  destruct data as [pc [pd [cl [du [cop [fc [fd [near val]]]]]]]].
  assert (dl:(d|cap a)).
  { eapply Z.divide_trans;[exact du|]. exists 429;unfold cap,upperCap;ring. }
  unfold reject in test. rewrite (proj2 (Nat.eqb_neq a 32) ltac:(lia)) in test.
  rewrite forallb_forall in test;specialize (test c (candidate _ _ _ _ lo pc cl fc)).
  rewrite forallb_forall in test;specialize (test d (candidate _ _ _ _ lo pd dl fd)).
  assert (x:cap a mod c=0) by (apply Z.mod_divide;[lia|exact cl]).
  assert (y:upperCap a mod d=0) by (apply Z.mod_divide;[lia|exact du]).
  unfold checkPair in test. rewrite x,y,cop,(stamp_passes _ _ _ fc),(stamp_passes _ _ _ fd) in test.
  rewrite !Z.eqb_refl in test. cbn [andb implb] in test.
  rewrite Bool.andb_true_iff,Z.ltb_lt,Z.eqb_eq,Z.mod_divide in test by lia.
  eapply Z.divide_trans;[|exact (proj2 test)]. apply Z.gcd_greatest;assumption.
Qed.

Lemma big_excluded p (pr:D.prime p) (hi:(100<p)%nat) j (low:0<j<=100)
    (div:(Z.of_nat p|j)) : False.
Proof. pose proof (Z.divide_pos_le _ _ (proj1 low) div);lia. Qed.

Lemma split_base p a b (pr:D.prime p) (lo:0<=a) (hi:0<=b)
    (div:(Z.of_nat p|a*b)) : (Z.of_nat p|a) \/ (Z.of_nat p|b).
Proof.
  replace a with (Z.of_nat (Z.to_nat a)) in * by lia.
  replace b with (Z.of_nat (Z.to_nat b)) in * by lia.
  rewrite <-Nat2Z.inj_mul,<-AllExponents.cast_div in div.
  rewrite <-!AllExponents.cast_div;exact (D.splitPrime _ _ _ pr div).
Qed.
Lemma prime_case p v (pr:D.prime p) (test:trial v=true)
    (div:(Z.of_nat p|v)) : Z.of_nat p=v.
Proof.
  destruct (prime_ok v test) as [lo h].
  assert (e:Z.of_nat (Z.to_nat v)=v) by lia.
  rewrite <-e in div. apply AllExponents.cast_div in div.
  destruct (proj2 h _ div);pose proof (proj1 pr);lia.
Qed.

Lemma barred n a p e (pr:D.prime p) (lo:(1<=a<=3)%nat) (hi:(100<p)%nat) (ne:(0<e)%nat)
    (hit:(R.ways n 16=2^(a*p^e))%nat) (old:Z.of_nat (a*p^e) mod full=Z.of_nat a) :
    ~(Z.of_nat p|full*forbidden a).
Proof.
  assert (part:(Z.of_nat p|Z.of_nat (a*p^e))).
  { apply AllExponents.cast_div,Nat.divide_mul_r.
    destruct e;[lia|]. rewrite Nat.pow_succ_r';apply Nat.divide_factor_l. }
  assert (which:(a=1 \/ a=2 \/ a=3)%nat) by lia.
  intro h.
  assert (pos:0<=forbidden a) by (destruct which as [-> | [-> | ->]];vm_compute;discriminate).
  destruct (split_base p full _ pr ltac:(unfold full;lia) pos h) as [yes|yes].
  - apply (big_excluded p pr hi (Z.of_nat a) ltac:(lia)). rewrite <-old.
    rewrite Z.mod_eq by (unfold full;lia).
    apply Z.divide_sub_r;[assumption|now apply Z.divide_mul_l].
  - destruct which as [-> | [-> | ->]].
    + change (Z.of_nat p|127*8191) in yes.
      destruct (split_base p 127 8191 pr ltac:(lia) ltac:(lia) yes) as [dv|dv].
      * rewrite (prime_case p 127 pr ltac:(vm_compute;reflexivity) dv) in part.
        exact (omit127_1 _ _ hit old part).
      * rewrite (prime_case p 8191 pr ltac:(vm_compute;reflexivity) dv) in part.
        exact (omit8191_1 _ _ hit old part).
    + rewrite (prime_case p 8191 pr ltac:(vm_compute;reflexivity) yes) in part.
      exact (omit8191_2 _ _ hit old part).
    + exact (big_excluded p pr hi 1 ltac:(lia) yes).
Qed.
