(* Only two small bases can pass the old label and a sixth-power test.
   The two absence certificates then eliminate those bases as well. *)
From Stdlib Require Import Arith PeanoNat ZArith Lia List Bool.
Require Import ResidueRow LabelProgram AllExponents CycleCertificate.
Require ShortPrice.
Import ListNotations.
Open Scope nat_scope.

Lemma on_grid b m t d (nz:0<m) (rem:b mod m=t) (part:Nat.divide d m) :
    Nat.divide d t <-> Nat.divide d b.
Proof.
  pose proof (Nat.div_mod b m ltac:(lia)) as eq;rewrite rem in eq.
  pose proof (Nat.divide_mul_l _ _ (b/m) part) as dv.
  split.
  - intro a. rewrite eq at 1. now apply Nat.divide_add_r.
  - intro a. apply (Nat.divide_add_cancel_r _ _ _ dv);now rewrite <-eq.
Qed.
Lemma factor_power p h e (pr:D.prime p) (hi:1<h) (div:Nat.divide h (p^e)) : Nat.divide p h.
Proof.
  destruct (D.prime_factor h hi) as [q [prime hit]].
  pose proof (D.primePower q p e prime (Nat.divide_trans _ _ _ hit div)) as step.
  destruct (proj2 pr q step) as [small | ->];[pose proof (proj1 prime);lia|exact hit].
Qed.
Lemma nonempty a p e m (nz:0<m) (factor:forall i,0<i<=100 -> Nat.divide i m)
    (pr:D.prime p) (low:1<=a<=3) : a*p^e mod m<>0.
Proof.
  intro eq. apply Nat.Lcm0.mod_divide in eq.
  assert (div:forall j,1<j<=7 -> Nat.divide p j).
  { intros j h;apply (factor_power p j e pr ltac:(lia)).
    apply (proj1 (Nat.mul_divide_cancel_l j _ a ltac:(lia))).
    exact (Nat.divide_trans _ _ _ (factor (a*j) ltac:(nia)) eq). }
  pose proof (Nat.gcd_greatest _ _ _ (div 5 ltac:(lia)) (div 7 ltac:(lia))).
  change (Nat.divide p 1) in H. apply Nat.divide_1_r in H;pose proof (proj1 pr);lia.
Qed.

Lemma high_label p a e m t (pr:D.prime p) (low:1<=a<=3) (hi:100<p) (nz:0<m)
    (factor:forall i,0<i<=100 -> Nat.divide i m)
    (rem:a*p^e mod m=t) (small:original t) : t=a.
Proof.
  assert (0<t) by (pose proof (nonempty a p e m nz factor pr low);lia).
  assert (t<=32) by (unfold original in small;lia).
  assert (ad:Nat.divide a t) by
    (apply (proj2 (on_grid _ _ _ _ nz rem (factor a ltac:(lia))));apply Nat.divide_factor_l).
  assert (td:Nat.divide t (a*p^e)) by
    (apply (proj1 (on_grid _ _ _ _ nz rem (factor t ltac:(lia))));apply Nat.divide_refl).
  destruct ad as [x tform]. rewrite Nat.mul_comm in tform;rewrite tform in td.
  apply Nat.mul_divide_cancel_l in td;[|lia].
  destruct (Nat.le_gt_cases x 1);[nia|].
  pose proof (Nat.divide_pos_le p x ltac:(lia)
    (factor_power p x e pr ltac:(lia) td));nia.
Qed.

Local Opaque R.ways.
Lemma large n b (late:33<n) (hit:R.ways n 16=2^b) : 32<b.
Proof.
  pose proof (ShortPrice.grows 34 n 16 late) as a.
  pose proof (R.larger 33 0 15 ltac:(lia)) as c.
  change (1<=R.ways 33 15) in c.
  change (R.ways (S 33) (S 15)<=R.ways n 16) in a. rewrite R.legal in a.
  pose proof (half 16) as d. change (R.ways 33 16=2^32) in d.
  destruct (Nat.lt_ge_cases 32 b);[assumption|].
  pose proof (Nat.pow_le_mono_r 2 b 32 ltac:(lia) ltac:(lia));lia.
Qed.

Local Open Scope Z_scope.
Definition screen p t :=
    match ((t mod (Z.gcd (p^6) full)) =? 0) with
    | true => ((p =? 11) && (t =? 11)) || ((p =? 13) && (t =? 13))
    | false => true end.
Lemma tested p t (hp:(2<=p<=100)%nat) (ht:(0<t)%nat) (old:original t)
   (div:(Z.gcd ((Z.of_nat p)^6) full | Z.of_nat t)) :
   (p=11 /\ t=11 \/ p=13 /\ t=13)%nat.
Proof.
  assert (all:forallb (fun q=>forallb (fun y=>screen (Z.of_nat q) (Z.of_nat y))
    (32%nat :: seq 1 16)) (seq 2 99)=true) by (vm_compute;reflexivity).
  rewrite forallb_forall in all;specialize (all p ltac:(apply in_seq;lia)).
  rewrite forallb_forall in all;specialize (all t ltac:(destruct old as [h|h];
    [right;apply in_seq;lia|left;lia])).
  unfold screen in all.
  assert (nz:Z.gcd ((Z.of_nat p)^6) full <> 0).
  { intro h. pose proof (Z.gcd_divide_r ((Z.of_nat p)^6) full) as v.
    rewrite h in v. apply Z.divide_0_l in v;unfold full in v;lia. }
  apply Z.mod_divide in div;[|exact nz].
  rewrite div,Z.eqb_refl in all. rewrite Bool.orb_true_iff,!Bool.andb_true_iff,!Z.eqb_eq in all;lia.
Qed.

Lemma sixth n a p e b (late:(33<n)%nat) (hit:(R.ways n 16=2^b)%nat)
    (low:(1<=a<=3)%nat) (form:(b=a*p^e)%nat) (bound:(2<=p<=100)%nat)
    (old:original (b mod (R.common 100))) : (6<=e)%nat.
Proof.
  assert (R.common 100<=b)%nat.
  { destruct (Nat.le_gt_cases (R.common 100) b) as [ge|tiny];[exact ge|].
    rewrite Nat.mod_small in old by lia. pose proof (large n b late hit).
    unfold original in old;lia. }
  apply Nat2Z.inj_le in H. rewrite (proj2 (proj2 exactPeriods)),form,Nat2Z.inj_mul,Nat2Z.inj_pow in H.
  destruct (Nat.le_gt_cases 6 e);[assumption|].
  pose proof (Z.pow_le_mono_l (Z.of_nat p) 100 (Z.of_nat e) ltac:(lia)).
  pose proof (Z.pow_le_mono_r 100 (Z.of_nat e) 5 ltac:(lia) ltac:(lia)).
  assert (small:3*100^5<full) by (vm_compute;reflexivity).
  nia.
Qed.

Lemma old_label n a p e (pr:D.prime p) (low:((1<=a<=3)%nat))
    (late:((33<n)%nat)) (hit:(R.ways n 16=2^(a*p^e))%nat) :
    (100<p)%nat /\ Z.of_nat (a*p^e) mod full=Z.of_nat a.
Proof.
  set (b:=(a*p^e)%nat) in *.
  pose proof (proj2 (proj2 certified) b (actual n b _ hit)) as old.
  pose proof (proj2 (proj2 exactPeriods)) as M.
  set (m:=R.common 100) in *.
  assert (nz:(0<m)%nat) by (assert (0<full) by (vm_compute;reflexivity);lia).
  assert (pos:(0<b mod m)%nat) by (pose proof (nonempty a p e m nz (R.all_divide 100) pr low);
    unfold b,m in *;lia).
  assert (z:Z.of_nat b mod full=Z.of_nat (b mod m)) by (rewrite Nat2Z.inj_mod,M;reflexivity).
  destruct (Nat.le_gt_cases p 100) as [hi|hi].
  - exfalso.
    assert (bound:((2<=p<=100)%nat)) by (pose proof (proj1 pr);lia).
    pose proof (sixth n a p e b late hit low eq_refl bound old) as large_e.
    assert (p6:((Z.of_nat p)^6|Z.of_nat b)).
    { unfold b. rewrite Nat2Z.inj_mul,Nat2Z.inj_pow;apply Z.divide_mul_r.
      replace (Z.of_nat e) with (6+(Z.of_nat e-6)) by lia.
      rewrite Z.pow_add_r by lia. apply Z.divide_factor_l. }
    assert (pass:(Z.gcd ((Z.of_nat p)^6) full|Z.of_nat (b mod m))).
    { rewrite <-z,Z.mod_eq by lia. apply Z.divide_sub_r.
      - eapply Z.divide_trans;[apply Z.gcd_divide_l|exact p6].
      - apply Z.divide_mul_l,Z.gcd_divide_r. }
    destruct (tested p _ bound pos old pass) as [[q r]|[q r]].
    + rewrite r in z. apply (omit121_11 n b hit z).
      eapply Z.divide_trans;[|exact p6]. rewrite q.
      apply Z.mod_divide;[lia|vm_compute;reflexivity].
    + rewrite r in z. apply (omit169_13 n b hit z).
      eapply Z.divide_trans;[|exact p6]. rewrite q.
      apply Z.mod_divide;[lia|vm_compute;reflexivity].
  - split;[exact hi|]. rewrite z;unfold b.
    exact (f_equal Z.of_nat (high_label p a e m (b mod m)%nat pr low hi nz (R.all_divide 100) eq_refl old)).
Qed.
