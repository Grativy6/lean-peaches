(* The large row is reduced twice. The signs must agree after
   projecting each shift onto its odd factor and onto the tiny gcd. *)
From Stdlib Require Import PeanoNat Arith List Lia ZArith Bool.
Require Import ResidueRow IntegerShifts OneFactor OddDescent PolynomialRows SplitRows.
Require CountGate PrimeLabel.
Import ListNotations.
Local Open Scope Z_scope.
Definition addresses := map Z.of_nat (seq 0 16).
Definition seed s := nth (Z.to_nat s) [89119522832;68719476769;34993570882;32599907459;81211570436;55969479173;2881672198;12214003719;79081361416;104332517385;101161025546;88915935243;68627922956;86324936717;33640153102;22279618575] 0.
Definition shifts a := if Nat.even a then [1;3;5;7;9;11;13;15] else [-1;0;6;8;10;12;14;16].
Definition highDigits z := z / bits (depth z).
Definition checked s :=
   (0 <=? seed s) && (seed s mod 16 =? s) && (sample (seed s) mod 2^33 =? 0) &&
   forallb (fun j => Z.of_nat (depth (seed s-j)) <=? 34) (shifts 1 ++ shifts 2).

Lemma inside x (lo:0<=x<16) : In x addresses.
Proof.
  unfold addresses;apply in_map_iff;exists (Z.to_nat x).
  split;[lia|apply in_seq;lia].
Qed.
Lemma inputs x (v:In x addresses) :
    0<=seed x /\ seed x mod 16=x /\ (2^33|sample (seed x)) /\
    forall j,In j (shifts 1++shifts 2) -> Z.of_nat (depth (seed x-j))<=34.
Proof.
  assert (ok:forallb checked addresses=true) by (vm_compute;reflexivity).
  rewrite forallb_forall in ok. specialize (ok x v). unfold checked in ok.
  rewrite !Bool.andb_true_iff,Z.leb_le,!Z.eqb_eq,Z.mod_divide,forallb_forall in ok by lia.
  destruct ok as [[[a b] c] d]. split;[exact a|split;[exact b|split;[exact c|]]].
  intros j h. now apply Z.leb_le,d.
Qed.

Lemma locate n b (late:(33<n)%nat) (hit:(R.ways n 16=2^b)%nat) :
    (2^37|Z.of_nat n-seed (Z.of_nat n mod 16)).
Proof.
  set (x:=Z.of_nat n mod 16).
  assert (lo:0<=x<16) by (unfold x;apply Z.mod_pos_bound;lia).
  destruct (inputs x (inside x lo)) as [a [b0 [c _]]].
  set (i:=Z.to_nat (seed x)).
  assert (eq:Z.of_nat i=seed x) by (unfold i;lia).
  assert (key:(i mod 16=n mod 16)%nat).
  { apply Nat2Z.inj. rewrite !Nat2Z.inj_mod,eq. exact b0. }
  assert (test:CountGate.paid 16 i (Z.of_nat 33)).
  { unfold CountGate.paid. rewrite <-eq,sample_eq in c;exact c. }
  assert (also:CountGate.paid 16 n (Z.of_nat 33)).
  { unfold CountGate.paid;rewrite hit,Nat2Z.inj_pow.
    pose proof (PrimeLabel.large n b late hit).
    replace (Z.of_nat b) with (Z.of_nat 33+(Z.of_nat b-Z.of_nat 33)) by lia.
    rewrite Z.pow_add_r by lia. apply Z.divide_factor_l. }
  pose proof (CountGate.share i n 33 key test also) as h;rewrite eq in h;exact h.
Qed.

Lemma precise z x (lo:0<x) (near:(2^37|x-z)) (cap:Z.of_nat (depth z)<=34) (nz:z<>0) :
  exists u, x=bits (depth z)*u /\ u mod 2=1 /\ u mod 8=highDigits z mod 8.
Proof.
  destruct (extract z nz) as [v e].
  assert (hv:highDigits z=2*v+1).
  { unfold highDigits. rewrite e at 1. rewrite Z.mul_comm,Z.div_mul;[reflexivity|apply nonzero]. }
  assert (dv:(bits (depth z)*8 | x-z)).
  { apply Z.divide_trans with (m:=2^37);[|exact near].
    exists (2^(34-Z.of_nat (depth z)));unfold bits.
    change (2^37=2^(34-Z.of_nat (depth z))*(2^Z.of_nat (depth z)*2^3)).
    rewrite <- !Z.pow_add_r by lia. f_equal;lia. }
  destruct dv as [k c]. exists (2*v+1+k*8).
  split;[nia|]. rewrite hv;split.
  - replace (2*v+1+k*8) with (1+(v+k*4)*2) by ring;rewrite Z_mod_plus_full;reflexivity.
  - apply Z_mod_plus_full.
Qed.

Lemma ready n b j (late:(33<n)%nat) (hit:(R.ways n 16=2^b)%nat)
    (range:-1<=j<=16) (odd:(Z.of_nat b-Z.max j 0) mod 2=1) :
    exists t w,0<=t /\ 0<w /\ w mod 2=1 /\
     (Z.of_nat n-j | 2^t*(6435*(7*(2^w-1)))).
Proof.
  pose proof (PrimeLabel.large n b late hit) as low.
  pose proof (count_power n b hit) as eq.
  assert (d:(Z.of_nat n-j | 720720*(2^Z.of_nat b-2^(Z.max j 0)))).
  { destruct (Z_lt_ge_dec j 0).
    - assert (j=(-1)) by lia;subst j.
      pose proof (upper n 8 ltac:(lia)) as h.
      change (Z.of_nat (S n)|1680*(amount n 16-1)) in h.
      replace (Z.of_nat n- -1) with (Z.of_nat (S n)) by lia.
      rewrite <-eq. eapply Z.divide_trans;[exact h|].
      exists 429; change (2^Z.max (-1) 0) with 1;ring.
    - pose proof (on_label n (Z.to_nat j) ltac:(lia) ltac:(lia)) as h.
      rewrite Z2Nat.id,eq in h by lia. rewrite Z.max_l by lia;exact h. }
  set (k:=Z.max j 0) in *.
  exists (4+k),(Z.of_nat b-k). split;[lia|split;[lia|split;[exact odd|]]].
  replace (Z.of_nat b) with (k+(Z.of_nat b-k)) in d at 1 by lia.
  rewrite Z.pow_add_r in d by lia. rewrite Z.pow_add_r by lia.
  change (2^4) with 16. replace (16*2^k*(6435*(7*(2^(Z.of_nat b-k)-1))))
    with (720720*(2^k*2^(Z.of_nat b-k)-2^k)) by ring;exact d.
Qed.

Definition matches a s r := forall j,In j (shifts a) ->
   lit (highDigits (seed s-j))=lit (Z.gcd (r-j) 6435).
Lemma indexes a j (mem:In j (shifts a)) :
   In j (shifts 1++shifts 2) /\ -1<=j<=16 /\
   (Z.of_nat a-Z.max j 0) mod 2=1 /\
   forall s,In s addresses -> seed s-j<>0.
Proof.
  unfold shifts in mem.
  destruct (Nat.even a) eqn:x.
  - apply Nat.even_spec in x. destruct x as [u x].
    split;[apply in_or_app;right;exact mem|].
    assert (ok:forallb (fun y=> (0 <=? y) && (y <=? 16) && (y mod 2 =? 1) &&
      forallb (fun s=>negb (seed s-y =? 0)) addresses) (shifts 2)=true)
      by (vm_compute;reflexivity).
    rewrite forallb_forall in ok;specialize (ok j mem).
    rewrite !Bool.andb_true_iff,!Z.leb_le,Z.eqb_eq,forallb_forall in ok.
    split;[lia|split].
    + rewrite x,Nat2Z.inj_mul,Z.max_l,Zminus_mod,Zmult_mod by lia.
      rewrite (proj2 (proj1 ok)). change (Z.of_nat 2) with 2.
      rewrite Z.mod_same,Z.mul_0_l by lia;reflexivity.
    + intros s h;apply Z.eqb_neq,Bool.negb_true_iff;exact (proj2 ok s h).
  - assert (Nat.odd a=true) by (now rewrite <- Nat.negb_even,x).
    apply Nat.odd_spec in H. destruct H as [u e].
    split;[apply in_or_app;left;exact mem|].
    assert (ok:forallb (fun y=> (-1 <=? y) && (y <=? 16) && (Z.max y 0 mod 2 =? 0) &&
      forallb (fun s=>negb (seed s-y =? 0)) addresses) (shifts 1)=true)
      by (vm_compute;reflexivity).
    rewrite forallb_forall in ok;specialize (ok j mem).
    rewrite !Bool.andb_true_iff,!Z.leb_le,Z.eqb_eq,forallb_forall in ok.
    split;[lia|split].
    + rewrite e,Nat2Z.inj_add,Nat2Z.inj_mul,Zminus_mod,Zplus_mod,Zmult_mod.
      rewrite (proj2 (proj1 ok)). change (Z.of_nat 2) with 2.
      rewrite Z.mod_same,Z.mul_0_l by lia;reflexivity.
    + intros s h;apply Z.eqb_neq,Bool.negb_true_iff;exact (proj2 ok s h).
Qed.

Theorem agrees n b a (late:(33<n)%nat) (hit:(R.ways n 16=2^b)%nat)
    (par:Z.of_nat b mod 2=Z.of_nat a mod 2) :
    matches a (Z.of_nat n mod 16) (Z.of_nat n mod 6435).
Proof.
  intros j h. destruct (indexes a j h) as [js [range [odd nz]]].
  assert (parity:(Z.of_nat b-Z.max j 0) mod 2=1) by
    (rewrite Zminus_mod,par,<-Zminus_mod;exact odd).
  destruct (ready n b j late hit range parity) as [t [w [tp [wp [wo div]]]]].
  set (s:=Z.of_nat n mod 16) in *.
  assert (v:In s addresses) by (apply inside,Z.mod_pos_bound;lia).
  pose proof (locate n b late hit) as near;fold s in near.
  assert (p:0<Z.of_nat n-j) by lia.
  destruct (precise (seed s-j) (Z.of_nat n-j) p
    ltac:(replace (Z.of_nat n-j-(seed s-j)) with (Z.of_nat n-seed s) by ring;exact near)
    (proj2 (proj2 (proj2 (inputs s v))) j js) (nz s v)) as [u [e [uo ul]]].
  pose proof (lamp _ _ _ _ _ p (Nat2Z.is_nonneg _) e uo tp wp wo div) as signal.
  assert (same:Z.gcd (Z.of_nat n mod 6435-j) 6435=Z.gcd (Z.of_nat n-j) 6435).
  { rewrite Z.gcd_comm,<- (Z.gcd_mod (Z.of_nat n mod 6435-j) 6435) by lia.
    replace (Z.of_nat n mod 6435-j) with (Z.of_nat n mod 6435+(-j)) by ring.
    rewrite Z.add_mod_idemp_l,Z.gcd_mod,Z.gcd_comm by lia;reflexivity. }
  rewrite same,<-signal;unfold lit;now rewrite ul.
Qed.
