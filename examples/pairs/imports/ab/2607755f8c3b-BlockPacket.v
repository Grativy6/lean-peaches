(* The Rocq reader speaks in finite ending words, following Room B's
   quadrillion basket. Full means exactly the degree at every sufficiently
   deep projection. The analytic input precedes any cut into blocks. *)
From Stdlib Require Import PeanoNat Arith ZArith List Bool Lia.
Require FourSites.
Import ListNotations.
Local Open Scope nat_scope.
Definition exact k :=
   exists d, forall r,d<=r -> exists xs:list nat,
       NoDup xs /\ (forall i, FourSites.reaches k r i <-> In i xs) /\ length xs=k.
Definition row b m t := b+2^m*t.
Definition full m t := exact (row 0 m t) /\ exact (row 1 m t).
Definition limit m q := 2^(m-q+1).
Definition lengthAt m s := 2^(m-s).
Definition window m q t s :=
   q<=s /\ s<=Nat.log2 m /\ lengthAt m s<t /\ 0<t mod lengthAt m s /\
   2*(t mod lengthAt m s)<lengthAt m s /\ t mod lengthAt m s<2^(m+s-2^s).
Definition test m q r t s :=
   window m q t s /\ q+2*r<=s /\ Nat.divide (2^(2*r)) (t/lengthAt m s).

(* One local coefficient per side and sample, with odd denominator.
   Neither a block quotient nor a lost row count appears in a packet. *)
Definition coefficient := nat -> nat -> (Z*Z).
Definition quadratic B t u (v:Z*Z) :=
    (snd v mod 2=1 /\ (Z.of_nat B * Z.of_nat B |
        Z.of_nat B * fst v * Z.of_nat u * Z.of_nat u -
        snd v * (Z.of_nat t-Z.of_nat u)))%Z.
Definition packet (c:coefficient) m q b t i x u :=
    2^q<=i /\ i<2^(Nat.log2 m+1) /\ 0<u /\ 0<x /\ x<t /\
    (1+b*i)*x=2^i*u /\ quadratic (lengthAt m (Nat.log2 i)) t u (c b i).
Definition supplied m q :=
   exists c:coefficient,forall b t,b<=1 -> t<=limit m q ->
     exact (row b m t) \/ exists i x u,packet c m q b t i x u.

Lemma log_pow n : Nat.log2 (2^n)=n.
Proof. now rewrite Nat.log2_pow2 by lia. Qed.
Lemma flow m s (a:s<=Nat.log2 m) : 2^s<=m \/ m=0.
Proof.
  destruct (Nat.eq_dec m 0);[auto|left].
  apply (proj2 (Nat.log2_le_pow2 m s ltac:(lia)));exact a.
Qed.
Lemma from_power j k (cd:2^j<2^k) : j<k.
Proof. now apply Nat.pow_lt_mono_r_iff in cd;try lia. Qed.
Lemma grow j k (a:j<=k) : 2^j<=2^k.
Proof. apply Nat.pow_le_mono_r;lia. Qed.
Lemma positive j : 0<2^j.
Proof. pose proof (Nat.pow_nonzero 2 j ltac:(lia));lia. Qed.
Lemma admissible p (lo:5<=p) : 4*(p+3)<=2^p.
Proof.
  induction lo;[vm_compute;lia|]. rewrite Nat.pow_succ_r';lia.
Qed.
Lemma wide m (late:28<=m) : 4<=Nat.log2 m /\ 4*(Nat.log2 m+3)<=m.
Proof.
  pose proof (Nat.log2_spec m ltac:(lia)) as [l h].
  assert (4<=Nat.log2 m).
  { destruct (Nat.le_gt_cases 4 (Nat.log2 m));[assumption|].
    pose proof (grow (S (Nat.log2 m)) 4 ltac:(lia));change (2^4) with 16 in *;lia. }
  destruct (Nat.eq_dec (Nat.log2 m) 4);[lia|].
  pose proof (admissible (Nat.log2 m) ltac:(lia));lia.
Qed.

Lemma floor_pow i (p:0<i) : 2^Nat.log2 i<=i<2^(Nat.log2 i+1).
Proof. rewrite Nat.add_1_r;now apply Nat.log2_spec. Qed.
Lemma bounds i q p (lo:2^q<=i) (hi:i<2^(p+1)) : q<=Nat.log2 i<=p.
Proof.
  pose proof (positive q).
  pose proof (floor_pow i ltac:(lia)).
  pose proof (from_power q (Nat.log2 i+1) ltac:(lia)).
  pose proof (from_power (Nat.log2 i) (p+1) ltac:(lia));lia.
Qed.

Lemma blocks m s q (lo:q<=s) (hi:s<=m) : limit m q=lengthAt m s * 2^(s-q+1).
Proof.
  unfold limit,lengthAt;rewrite <-Nat.pow_add_r;f_equal;lia.
Qed.
