From Stdlib Require Import List ZArith Arith Lia.
Require Import PolynomialRows SplitRows Separate.
Require RowScale OddArithmetic.
Open Scope Z_scope.

Definition fee (k:nat) := if Nat.eqb (k mod 2) 0 then 0%nat else (k/2)%nat.
Definition ticket (k w:nat) := ((k-1)*w+fee k)%nat.

Lemma saturated n k : (n<=k)%nat -> RowScale.ways n k=OddArithmetic.power n.
Proof.
  intro H. induction H;[apply RowScale.all|].
  cbn [RowScale.ways]. rewrite F.out by lia. lia.
Qed.
Lemma top k x :
  2*(leading k+Z.of_nat k*x)=Z.of_nat k*(2*x+3-Z.of_nat k).
Proof.
  unfold leading. induction k;[cbn;ring|].
  cbn [u]. rewrite Nat2Z.inj_succ. nia.
Qed.
Lemma exact_fact k :
   (bits (depth (fact k)) | fact k) /\ ~(bits (S (depth (fact k))) | fact k).
Proof.
  assert (F0:0<fact k).
  { induction k;[easy|]. cbn [fact]. apply Z.mul_pos_pos;lia. }
  destruct (extract (fact k) ltac:(lia)) as [z E]. split.
  - exists (2*z+1). rewrite E at 1. ring.
  - rewrite twice. intros [y Y].
    assert (2*z+1=y*2).
    { apply (proj1 (Z.mul_cancel_l _ _ (bits (depth (fact k))) (nonzero _))).
      rewrite <-E,Y at 1. ring. }
    lia.
Qed.

Lemma obstruction k x v :
   (2<=k)%nat -> ~(bits (S v) | fact k) ->
   (bits (v+fee k) | leading k+Z.of_nat k*Z.of_nat x) ->
   (bits (v+fee k) | poly k (Z.of_nat x)) -> False.
Proof.
  intros K U D R. unfold fee in D,R. destruct (Nat.eqb_spec (k mod 2) 0) as [A|A].
  - rewrite Nat.add_0_r in D.
    pose proof (Z.mul_divide_mono_l _ _ 2 D) as E. rewrite top,<-twice in E.
    replace (Z.of_nat k*(2*Z.of_nat x+3-Z.of_nat k)) with
      ((2*(Z.of_nat x+1-Z.of_nat (k/2))+1)*Z.of_nat k) in E
      by (pose proof (Nat.div_mod k 2 ltac:(lia));nia).
    apply discard in E. apply U. destruct k;[lia|].
    cbn [fact]. now apply Z.divide_mul_l.
  - set (h:=(k/2-1)%nat).
    pose proof (Nat.div_mod k 2 ltac:(lia)) as DV. pose proof (Nat.mod_upper_bound k 2 ltac:(lia)) as MB.
    assert (K0:k=(2*h+3)%nat) by (unfold h;lia).
    assert (KT:(k/2=S h)%nat) by lia.
    replace (leading k+Z.of_nat k*Z.of_nat x) with
       ((2*(Z.of_nat h+1)+1)*(Z.of_nat x-Z.of_nat h)) in D
       by (pose proof (top k (Z.of_nat x));nia).
    apply discard in D.
    assert (E:(bits (v+k/2) | poly k (Z.of_nat x)-poly k (Z.of_nat h))).
    { pose proof (monic k) as P. destruct k;[lia|].
      destruct (proj2 (proj2 P) (Z.of_nat h)) as [g [_ J]].
      rewrite J. now apply Z.divide_mul_l. }
    pose proof (Z.divide_sub_r _ _ _ R E) as F0.
    replace (poly k (Z.of_nat x)-(poly k (Z.of_nat x)-poly k (Z.of_nat h)))
       with (poly k (Z.of_nat h)) in F0 by ring.
    rewrite poly_eq,saturated in F0 by lia.
    unfold OddArithmetic.power in F0. rewrite Nat2Z.inj_pow,KT in F0.
    change (bits (v+S h) | fact k*bits h) in F0.
    replace (v+S h)%nat with (S v+h)%nat in F0 by lia.
    rewrite concat,Z.mul_divide_cancel_r in F0 by apply nonzero.
    exact (U F0).
Qed.

Theorem cap k w (s:list nat) :
   (2<=k)%nat -> NoDup s -> apart w s ->
   (forall x, In x s -> Nat.divide (OddArithmetic.power (ticket k w)) (RowScale.ways x k)) ->
   (length s<=k)%nat.
Proof.
  intros K N A L. destruct (le_dec (length s) k) as [ok|big];[auto|].
  assert (M:(k<length s)%nat) by lia.
  destruct (exact_fact k) as [V U]. set (v:=depth (fact k)) in *.
  assert (H:paid s (poly k) (v+fee k+(k-1)*w)).
  { intros n I. pose proof (cast_div _ _ (L n I)) as J.
    unfold OddArithmetic.power in J. rewrite Nat2Z.inj_pow in J.
    change (bits (ticket k w) | Z.of_nat (RowScale.ways n k)) in J.
    replace (v+fee k+(k-1)*w)%nat with (v+ticket k w)%nat by (unfold ticket;lia).
    rewrite concat,poly_eq. destruct V as [y Y],J as [z Z0]. exists (y*z).
    fold v. rewrite Y,Z0. ring. }
  destruct s as [|x l];[cbn in M;lia|]. assert (X:In x (x::l)) by (left;easy).
  exfalso. apply (obstruction k x v K U).
  - pose proof (monic k) as P. destruct k as [|j];[lia|].
    replace (S j-1)%nat with j in H by lia.
    apply (diagonal j w _ _ (x::l) _ _ _ P H A ltac:(lia) N).
    intros y Y. exact (together j w _ _ _ _ _ _ _ P H A M N X Y).
  - apply (lower _ _ _ (Nat.le_add_r _ _) (H _ X)).
Qed.
