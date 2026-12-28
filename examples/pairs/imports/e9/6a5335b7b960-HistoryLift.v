(* One increasing sequence, retaining both input and output endings. *)
From Stdlib Require Import Arith ZArith Lia.
Require Import PolynomialRows SplitRows PairCut SlopeAt OddCarry TwoChoice OddSide.
Require RowScale.
Open Scope Z_scope.

Definition fromRow k D p w y n0 : nat -> Z :=
  nat_rect (fun _=>Z) n0 (fun j n=>move k n j D p w y) .

Lemma unit_mono p d j : (d<=j)%nat -> (unitAt p d | unitAt p j).
Proof.
  intro L. destruct (raise_bits d j L) as [v V].
  destruct (nested_power p d j L) as [u U].
  exists (v*u). unfold unitAt. rewrite V,U;ring.
Qed.

Section path.
Variable k:nat.
Variables D p:Z.
Variable w:nat.
Variables y start:Z.
Hypotheses (K:(0<k)%nat) (DD:0<D) (PP:0<p) (OD:Z.Odd D) (OP:Z.Odd p)
  (J:dp (Z.of_nat k) k=D*bits w) (I:ready k D p y 0 start).
Local Abbreviation n := (fromRow k D p w y start).

Lemma valid d : ready k D p y d (n d).
Proof. induction d;[exact I|]. exact (proj1 (step_ok _ _ _ _ _ d _ K DD PP OD OP J IHd)). Qed.
Lemma rise_step d : n d < n (S d) /\ (unitAt p d|n (S d)-n d).
Proof. exact (proj2 (step_ok _ _ _ _ _ d _ K DD PP OD OP J (valid d))). Qed.
Lemma rise_all d j : (d<j)%nat -> n d<n j.
Proof.
  intro H;induction H.
  - exact (proj1 (rise_step d)).
  - eapply Z.lt_trans;[exact IHle|exact (proj1 (rise_step _))].
Qed.
Lemma prior d j : (d<=j)%nat -> (unitAt p d|n j-n d).
Proof.
  intro H;induction H.
  - rewrite Z.sub_diag;apply Z.divide_0_r.
  - replace (n (S m)-n d) with ((n (S m)-n m)+(n m-n d)) by ring.
    apply Z.divide_add_r;[|exact IHle].
    eapply Z.divide_trans;[apply (unit_mono _ _ _ H)|exact (proj2 (rise_step m))].
Qed.

(* One spare p above depth d absorbs all the odd factors of the
   denominator, even if the same factors occur in the requested bases. *)
Lemma reads d u : (fact k|bits u*p) ->
   (unitAt p d|count k (n d)-y).
Proof.
  intros [c C]. destruct (valid d) as [N [_ [L [_ A]]]].
  unfold due in A.
  assert (H:poly k (n d)=fact k*count k (n d)).
  { unfold count;rewrite <-poly_eq,Z2Nat.id by lia. reflexivity. }
  rewrite H,<-Z.mul_sub_distr_l in A.
  set (z:=count k (n d)-y) in *.
  assert (G:(p*p^Z.of_nat d | bits u*p*z)).
  { rewrite C. replace (c*fact k*z) with (c*(fact k*z)) by ring.
    apply Z.divide_mul_r. eapply Z.divide_trans;[|exact A].
    exists (D*D);unfold scale,block;ring. }
  replace (bits u*p*z) with (p*(bits u*z)) in G by ring.
  apply Z.mul_divide_cancel_l in G;[|lia].
  assert (V:(p^Z.of_nat d|z)).
  { apply (Z.gauss _ _ _ G). rewrite Z.gcd_comm. apply cop;now apply odd_exp. }
  destruct L as [b B]. rewrite B,Z.mul_comm in V. apply Z.gauss in V;[|rewrite Z.gcd_comm;apply cop;now apply odd_exp].
  destruct V as [g G0]. exists g. unfold unitAt;rewrite B,G0;ring.
Qed.
End path.

Lemma adjust m p s d :
    (Z.of_nat m|bits s*p) -> (Z.of_nat (m^d)|unitAt p ((S s)*d)).
Proof.
  intro D. rewrite Nat2Z.inj_pow.
  eapply Z.divide_trans;[apply (lift_power _ _ d D)|].
  rewrite Z.pow_mul_l. unfold unitAt.
  destruct (nested_power p d (S s*d) ltac:(nia)) as [b B].
  assert (G:(bits s)^Z.of_nat d=bits (s*d)).
  { unfold bits. rewrite Nat2Z.inj_mul,Z.pow_mul_r by lia. reflexivity. }
  rewrite G,B. destruct (raise_bits (s*d) (S s*d) ltac:(nia)) as [c C].
  rewrite C. exists (c*b);ring.
Qed.

Lemma agree m a b : (0<m)%nat -> (Z.of_nat m | Z.of_nat a-Z.of_nat b) ->
   (a mod m = b mod m)%nat.
Proof.
  intros M [v V]. apply Nat2Z.inj. rewrite !Nat2Z.inj_mod.
  replace (Z.of_nat a) with (Z.of_nat b+v*Z.of_nat m) by lia.
  rewrite Z.mod_add by lia;reflexivity.
Qed.

Open Scope nat_scope.

Definition history m k b (f:nat->nat) :=
   (forall d, k<f d) /\ (forall d j, d<j -> f d<f j) /\
   (forall d j, d<=j -> f j mod m^d=f d mod m^d) /\
   (forall d,RowScale.ways (f d) k mod m^d=2^b mod m^d).

Definition follows k D p w b x s (d:nat) :=
    Z.to_nat (fromRow k D p w (bits b) x (S s*d)).

Theorem coherent k D p w s u b x m :
    0<k -> (0<D)%Z -> (0<p)%Z -> Z.Odd D -> Z.Odd p ->
    dp (Z.of_nat k) k=(D*bits w)%Z -> ready k D p (bits b) 0 x ->
    (fact k|bits u*p)%Z -> 1<m -> (Z.of_nat m|bits s*p)%Z ->
    history m k b (follows k D p w b x s).
Proof.
  intros K DD PP OD OP B A F M R.
  pose proof (valid _ _ _ _ _ _ K DD PP OD OP B A) as H.
  unfold history,follows. split.
  - intro d;pose proof (proj1 (H (S s*d)));lia.
  - split.
    + intros d j C. apply Z2Nat.inj_lt;try (pose proof (proj1 (H (S s*d)));lia);
        try (pose proof (proj1 (H (S s*j)));lia).
      apply (rise_all _ _ _ _ _ _ K DD PP OD OP B A);nia.
    + split.
      * intros d j C. apply agree;[pose proof (Nat.pow_nonzero m d ltac:(lia));lia|].
        pose proof (proj1 (H (S s*d))). pose proof (proj1 (H (S s*j))).
        rewrite !Z2Nat.id by lia.
        eapply Z.divide_trans;[exact (adjust _ _ _ _ R)|].
        apply (prior _ _ _ _ _ _ K DD PP OD OP B A);nia.
      * intro d. apply agree;[pose proof (Nat.pow_nonzero m d ltac:(lia));lia|].
        rewrite (Nat2Z.inj_pow 2 b). eapply Z.divide_trans;[exact (adjust _ _ _ _ R)|].
        exact (reads _ _ _ _ _ _ K DD PP OD OP B A (S s*d) u F).
Qed.
