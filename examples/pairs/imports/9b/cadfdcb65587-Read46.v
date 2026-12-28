From Stdlib Require Import Arith ZArith Lia List.
Require Import AffineRows OddSteps PolynomialRows WidthCounts SplitRows Suffixes PlanTree46 FineCells.
Require RowScale AllEndings.
Import ListNotations.
Open Scope Z_scope.

Lemma trim_value w : forall r q x, (r<2^w)%nat ->
   value (trim w r q) x = value q (Z.of_nat r + bits w*x).
Proof.
  induction w as [|w h];intros r q x a.
  - change (r<1)%nat in a. replace r with O by lia.
    cbn [trim]. change (bits O) with 1. rewrite Z.mul_1_l, Z.add_0_l. reflexivity.
  - rewrite Nat.pow_succ_r in a by lia.
    pose proof (Nat.div2_odd r) as e.
    assert (b:(Nat.div2 r < 2^w)%nat) by lia.
    cbn [trim]. rewrite h by assumption. rewrite twin_value,twice.
    f_equal. destruct (Nat.odd r); cbn [Nat.b2n] in e;lia.
Qed.

Lemma branch_value r (a:(r<2^13)%nat) x :
    value (branch r) (Z.of_nat x) = fact 46 * Z.of_nat (valueAt r x).
Proof.
  unfold branch,valueAt,address. rewrite trim_value by assumption.
  rewrite (proj2 (value_pair _ _)),<-poly_eq,Nat2Z.inj_add,Nat2Z.inj_mul,Nat2Z.inj_pow.
  reflexivity.
Qed.

Lemma active w p l v q : fits w p l q (live v)=true -> live_at (w+v) (value q).
Proof.
  destruct q as [|a [|b q]];try discriminate. cbn [fits]. rewrite !Bool.andb_true_iff.
  intros [[[_ A] B] C]. exact (live_value _ _ _ _ A B C).
Qed.

Lemma translation x y d :
    (x mod 2^d=y mod 2^d)%nat <-> (bits d|Z.of_nat x-Z.of_nat y).
Proof.
  rewrite <-Nat2Z.inj_iff,!Nat2Z.inj_mod,!Nat2Z.inj_pow.
  change (Z.of_nat x mod bits d = Z.of_nat y mod bits d <-> (bits d|Z.of_nat x-Z.of_nat y)).
  split.
  - intro h. rewrite <-Z.mod_divide by apply nonzero. rewrite Zminus_mod,h,Z.sub_diag.
    now apply Z.mod_0_l,nonzero.
  - intros [u h]. replace (Z.of_nat x) with (Z.of_nat y+u*bits d) by lia.
    rewrite Z.mod_add by apply nonzero. reflexivity.
Qed.

Lemma unscale a b u z :
   (bits (a+b)|bits a*(2*u+1)*z) <-> (bits b|z).
Proof.
  rewrite concat,<-Z.mul_assoc. split.
  - intros [t T]. apply (discard _ u). exists t.
    apply (proj1 (Z.mul_cancel_l _ _ (bits a) (nonzero a))). rewrite T. ring.
  - intros [t ->]. exists ((2*u+1)*t). ring.
Qed.

Lemma fee : exists u, fact 46 = bits 42*(2*u+1).
Proof. exists ((fact 46/bits 42)/2). vm_compute;reflexivity. Qed.

Theorem precision r v : cell r v -> forall x y j,
  (valueAt r x mod 2^(v+j)=valueAt r y mod 2^(v+j) <-> x mod 2^j=y mod 2^j)%nat.
Proof.
  intro c. intros x y j. destruct (unpack _ _ c) as [a [_ h]].
  destruct (proj2 (active _ _ _ _ _ h) (Z.of_nat x) (Z.of_nat y)) as [b T].
  destruct fee as [u f].
  rewrite !translation, <-(unscale 42 (v+j) u).
  rewrite <-f,Z.mul_sub_distr_l,<- !branch_value by assumption.
  rewrite T,Nat.add_assoc.
  replace ((Z.of_nat x-Z.of_nat y)*bits (42+v)*(2*b+1))
      with (bits (42+v)*(2*b+1)*(Z.of_nat x-Z.of_nat y)) by ring.
  apply unscale.
Qed.

Open Scope nat_scope.
Lemma reached r v : cell r v -> forall j, exists x, Nat.divide (2^(v+j)) (valueAt r x).
Proof.
  intros c j. destruct (unpack _ _ c) as [a [_ h]].
  pose proof (evaluate 42 5 (v+j) _ _ 13 0 h 0) as H.
  cbn [at_width] in H. replace (0-(v+j-v)) with 0 in H by lia.
  change (size 0 (keep (value (branch r)) (42+(v+j)) 0) 1) in H.
  inversion H as [|? T|];subst. destruct T as [x [_ X]].
  exists x. unfold valueAt.
  apply (proj1 (transfer 46 42 (address r x) (v+j) fee)).
  rewrite poly_eq. rewrite branch_value in X by exact a. exact X.
Qed.
