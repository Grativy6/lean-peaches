From Stdlib Require Import Arith PeanoNat Lia ZArith List Bool.
Require Import ResidueRow LabelProgram AllExponents PrimeLabel IntegerShifts OneFactor
  NeighborData FarRow SightLine GateList AfterGate.
Require ShortPrice FullTable BothCaps ClaimOnce CountGate.
Import ListNotations.
Local Open Scope Z_scope.

Definition low n := Z.of_nat n mod 16.
Definition rem n := Z.of_nat n mod 6435.

Lemma parity a p e (pr:D.prime p) (hi:(16<p)%nat) :
    Z.of_nat (a*p^e) mod 2=Z.of_nat a mod 2.
Proof.
  assert (e1:Z.of_nat p mod 2=1).
  { pose proof (Z.mod_pos_bound (Z.of_nat p) 2 ltac:(lia)).
    destruct (Z.eq_dec (Z.of_nat p mod 2) 0) as [v|v];[|lia].
    apply Z.mod_divide in v;[|lia]. change (Z.of_nat 2|Z.of_nat p) in v.
    apply AllExponents.cast_div in v. destruct (proj2 pr _ v);lia. }
  assert (power:Z.of_nat (p^e) mod 2=1).
  { induction e;[reflexivity|]. rewrite Nat.pow_succ_r',Nat2Z.inj_mul,Zmult_mod,e1,IHe;reflexivity. }
  rewrite Nat2Z.inj_mul,Zmult_mod,power,Z.mul_1_r,Z.mod_mod by lia;reflexivity.
Qed.
Lemma entered n a p e (pr:D.prime p) (hi:(16<p)%nat) (late:(33<n)%nat)
    (eq:(R.ways n 16=2^(a*p^e))%nat) (verified:table a=true) : answers a (low n) (rem n)=true.
Proof.
  apply read;[exact verified|apply inside| |exact (agrees _ _ _ late eq (parity a p e pr hi))];
    unfold low,rem;apply Z.mod_pos_bound;lia.
Qed.
Lemma after n b (lo:(16<n)%nat) (other:n<>33%nat) (eq:(R.ways n 16=2^b)%nat) : (33<n)%nat.
Proof.
  pose proof (ShortPrice.half_count n 16 (conj lo (ex_intro _ b eq))).
  lia.
Qed.
Theorem narrow n a p e (lo:(1<=a<=3)%nat) (pr:D.prime p) (ne:(0<e)%nat)
    (late:(33<n)%nat) (eq:(R.ways n 16=2^(a*p^e))%nat) : goal a (low n) (rem n)=true.
Proof.
  destruct (old_label _ _ _ _ pr lo late eq) as [bound label].
  assert (cases:(a=1 \/ a=2 \/ a=3)%nat) by lia.
  assert (ok:table a=true) by (destruct cases as [-> | [-> | ->]];
    [exact FullTable.one | exact FullTable.two | exact FullTable.three]).
  pose proof (entered _ _ _ _ pr ltac:(lia) late eq ok) as h.
  unfold answers in h. rewrite !Bool.orb_true_iff in h.
  destruct h as [[win|tiny]|none];[exact win| |];exfalso.
  - rewrite Bool.andb_true_iff,Nat.eqb_eq,Z.ltb_lt in tiny.
    destruct tiny as [-> bad]. unfold rem in bad.
    pose proof (three_residues n _ eq label).
    pose proof (Z.div_mod (Z.of_nat n) 6435 ltac:(lia)).
    pose proof (Z.div_mod (Z.of_nat n) 25 ltac:(lia)).
    pose proof (Z.div_mod (Z.of_nat n mod 6435) 5 ltac:(lia)).
    pose proof (Z.mod_pos_bound (Z.of_nat n mod 6435) 5 ltac:(lia));lia.
  - assert (small:reserve a<Z.of_nat p).
    { destruct cases as [-> | [-> | ->]].
      - change (1<Z.of_nat p);lia.
      - change (3<Z.of_nat p);lia.
      - change (7<Z.of_nat p);lia. }
    destruct (get_pair n a p e pr ltac:(lia) ltac:(lia) small ltac:(lia) eq) as [c [d dat]].
    apply (barred _ _ _ _ pr lo bound ne eq label).
    exact (reduced _ _ _ _ _ _ lo dat none).
Qed.

Theorem far_record n p e (pr:D.prime p) (range:far p) (late:(33<n)%nat)
    (eq:(R.ways n 16=2^(32*p^e))%nat) : low n=1 /\ rem n=33.
Proof.
  pose proof (entered _ _ _ _ pr (proj1 range) late eq FullTable.firstAgain) as test.
  assert (safe:reserve 32<Z.of_nat p).
  { pose proof (proj1 (proj2 range));change (3095468828852400+1<Z.of_nat p) in H.
    change (4294967295<Z.of_nat p);lia. }
  destruct (get_pair n 32 p e pr (proj1 range) ltac:(lia) safe ltac:(lia) eq) as [c [d dat]].
  destruct (force _ _ _ _ _ range dat) as [-> ->].
  destruct dat as [_ [_ [_ [_ [_ [a [b _]]]]]]].
  change ((((low n =? 1) && (rem n =? 33) || (false && (2 <? rem n mod 5))) ||
    negb (admits (low n) (rem n) 33 && admits (low n+1) (rem n+1) 34))%bool=true) in test.
  unfold low,rem in test. rewrite (stamp_passes _ _ _ a),(stamp_passes _ _ _ b) in test;cbn [andb negb] in test.
  rewrite !Bool.orb_false_r,Bool.andb_true_iff,!Z.eqb_eq in test;exact test.
Qed.
