From Stdlib Require Import List ZArith Arith Bool Lia.
Require Import ResidueRow TurnsScreen LiftLabels LabelProgram AllExponents.
Import ListNotations.
Require Import CutoffSteps LastTurns JoinPrefix.
Local Open Scope nat_scope.
Require Import EighteenRows.

Lemma sevenOne : D.prime 71.
Proof. apply prime_test;vm_compute;reflexivity. Qed.

Lemma extra_index Q : exists t j,
   t=18+j*71 /\ forall d,d<=Q -> ~Nat.divide 71 d -> Nat.divide d t.
Proof.
  assert (prod:exists a,~Nat.divide 71 a /\
        forall d,d<=Q -> ~Nat.divide 71 d -> Nat.divide d a).
  { induction Q as [|k IH].
    - exists 1;split;[exact (F.noUnit 71 sevenOne)|].
      intros d l e;replace d with 0 in e by lia;exfalso;apply e,Nat.divide_0_r.
    - destruct IH as [a [miss H]].
      destruct (F.divides 71 (S k) sevenOne) as [dv|dv].
      + exists a;split;[easy|]. intros d u v. apply H;[|easy].
        destruct (Nat.eq_dec d (S k));[subst;easy|lia].
      + exists (a*S k);split.
        * intro D0;destruct (D.splitPrime _ _ _ sevenOne D0);easy.
        * intros d u v. destruct (Nat.eq_dec d (S k)) as [->|e];[apply Nat.divide_factor_r|].
          apply Nat.divide_mul_l,H;easy || lia. }
  destruct prod as [a [out allD]].
  assert (pos:0<a) by (destruct a;[exfalso;apply out,Nat.divide_0_r|lia]).
  destruct (Nat.gcd_bezout_pos a 71 pos) as [u [v eq]].
  rewrite (coprime _ _ sevenOne out) in eq.
  exists ((18*u)*a),(18*v);split;[nia|].
  intros d s r;apply Nat.divide_mul_r,allD;easy.
Qed.

Lemma ordinary p t (pr:D.prime p) (lo:16<p) (d:Nat.divide (p-1) t) :
  R.ways 16 16 mod p = 2^(16+R.common 70*t) mod p.
Proof.
  destruct d as [v E]. rewrite (saturated 16 16 (Nat.le_refl _)).
  apply Nat2Z.inj. rewrite !Nat2Z.inj_mod,!Nat2Z.inj_pow.
  change (Z.of_nat 2) with 2%Z.
  assert (b:wraps (Z.of_nat p) (Z.of_nat (p-1))).
  { pose proof (returns p pr ltac:(lia)) as H. apply (f_equal Z.of_nat) in H.
    rewrite Nat2Z.inj_mod,Nat2Z.inj_pow in H;exact H. }
  pose proof (shifted (Z.of_nat p) (Z.of_nat (p-1)) (Z.of_nat 16)
    ltac:(lia) ltac:(lia) ltac:(lia) b) as x.
  rewrite x,(shifted (Z.of_nat p) (Z.of_nat (p-1)) (Z.of_nat (16+R.common 70*t))
     ltac:(change (1<Z.of_nat p)%Z;lia) ltac:(lia) ltac:(lia) b).
  rewrite E,Nat2Z.inj_add,!Nat2Z.inj_mul,Z.mul_assoc,Z.mod_add by lia;easy.
Qed.

Local Open Scope Z_scope.
Lemma level70 : Z.of_nat (R.common 70)=m70.
Proof. rewrite cast_common;vm_compute;reflexivity. Qed.
Lemma level71 : Z.of_nat (R.common 71)=m71.
Proof. rewrite cast_common;vm_compute;reflexivity. Qed.
Lemma cutStep t j (e:t=(18+j*71)%nat) :
    Z.of_nat (16+R.common 70*t) mod m71=extra.
Proof.
  rewrite e,!Nat2Z.inj_add,!Nat2Z.inj_mul,level70,Nat2Z.inj_add,Nat2Z.inj_mul.
  replace (Z.of_nat 16 + m70 * (Z.of_nat 18 + Z.of_nat j * Z.of_nat 71))
    with (extra+Z.of_nat j*m71) by
     (change (Z.of_nat 16) with 16;change (Z.of_nat 18) with 18;
      change (Z.of_nat 71) with 71;unfold extra;rewrite (eq_refl:m71=m70*71);ring).
  rewrite Z.mod_add by (unfold m71;lia).
  apply Z.mod_small;unfold extra,m70,m71;lia.
Qed.
Theorem witness : exists n b, fits prior n b /\ Z.of_nat b mod m71=extra.
Proof.
  destruct (extra_index prior) as [t [j [e H]]].
  pose proof (cutStep t j e) as E.
  assert (exists n,fits prior n (16+R.common 70*t)).
  { apply assemble;intros p pr l cap.
    destruct (F.divides 71 (p-1) sevenOne) as [a|a].
    - apply (hit_special _ _ pr l cap a E).
    - exists 16%nat. exact (ordinary p t pr l (H (p-1)%nat (Nat.le_trans _ _ _ (Nat.le_sub_l _ _) cap) a)). }
  destruct H0 as [n K]. exists n,(16+R.common 70*t)%nat;exact (conj K E).
Qed.
