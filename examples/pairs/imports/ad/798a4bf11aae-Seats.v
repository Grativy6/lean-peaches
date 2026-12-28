(* A shared ending forces the same polynomial branch. The slope on
   that branch loses under twenty digits, even at unbounded addresses. *)
From Stdlib Require Import Arith PeanoNat List ZArith Lia.
Require Import CountGate ClaimOnce LongOrShort PolynomialRows PolynomialJump
  ZeroLabels ActualBytes WhichBits.
Require RowScale.
Import ListNotations.
Open Scope Z_scope.

Lemma powerTail x k (hx:hit x k) :
    (bits (2*k)| Z.of_nat (RowScale.ways x k)).
Proof.
  destruct (hit_size _ _ hx) as [_ [b [lo [_ avail]]]].
  apply (paid_less k x _ (Z.of_nat b));[lia|exact avail].
Qed.

Lemma ordered k F A x y w xs (terms:family k F A) (data:Data k w xs)
    (boxes:engine k F A) (front:prefix k) (lt:(x<y)%nat)
    (hx:hit x k) (hy:hit y k) (ex:x<>(2*k+1)%nat)
    (same:low (Z.of_nat x)=low (Z.of_nat y)) : False.
Proof.
  assert (big:262146<=level x) by
    (destruct (Z_lt_ge_dec (level x) 262146);[exfalso;apply ex;apply front;assumption|lia]).
  assert (later:level x<=level y) by (unfold level;pose proof (Nat.log2_le_mono x y ltac:(lia));lia).
  destruct (locate k w xs data x (powerTail x k hx)) as [s [hs [sx ax]]].
  destruct (locate k w xs data y (powerTail y k hy)) as [t [ht [ty ay]]].
  assert (s=t) by (apply (proj1 (project low xs (NoDup_map_inv _ _ (unique data))) (unique data)
    s t hs ht);congruence). subst t.
  set (a:=(Z.of_nat k-1)*level x).
  assert (ok:0<=a /\ a+20<=Z.of_nat k*(level x-6) /\ a+20<=Z.of_nat k*(level y-6))
    by (unfold a;destruct terms as [[-> _]|[-> _]];lia).
  assert (room:forall n, hit n k -> level x<=level n ->
      (bits (Z.to_nat a+20)|poly k (Z.of_nat n))).
  { intros n hn le. rewrite poly_eq. apply Z.divide_mul_r.
    eapply paid_less;[|exact (heavy _ _ _ n terms ltac:(lia) hn)].
    destruct terms as [[-> _]|[-> _]];lia. }
  pose proof (extra_digits _ _ _ _ _ (Z.to_nat a) (Z.to_nat a+20) sx ty
     (proj1 (proj2 (proj2 (sample data s hs)))) (Nat.le_refl _)
     (room x hx ltac:(lia)) (room y hy later)) as near.
  unfold bits in near. rewrite Z2Nat.id in near by lia.
  exact (exclude _ _ _ _ _ terms boxes lt hx hy big near).
Qed.

Definition onePer k :=
   forall x y,hit x k -> hit y k -> x<>(2*k+1)%nat -> y<>(2*k+1)%nat ->
     low (Z.of_nat x)=low (Z.of_nat y) -> x=y.

Lemma one_per k F A w xs (terms:family k F A) (data:Data k w xs)
    (boxes:engine k F A) (front:prefix k) : onePer k.
Proof.
  intros x y hx hy ex ey same. destruct (Nat.lt_trichotomy x y) as [lt|[eq|gt]];[|assumption|];exfalso.
  - exact (ordered _ _ _ _ _ _ _ terms data boxes front lt hx hy ex same).
  - exact (ordered _ _ _ _ _ _ _ terms data boxes front gt hy hx ey (eq_sym same)).
Qed.

Lemma hit_label x k (h:hit x k) : ending k (low (Z.of_nat x)).
Proof.
  exists x;split;[|reflexivity].
  destruct (hit_size _ _ h) as [_ [b [lo [_ avail]]]].
  eapply paid_less;[|exact avail];lia.
Qed.

Lemma identify k m (one:onePer k) (keys:separates k m) x y
    (hx:hit x k) (hy:hit y k) (ex:x<>(2*k+1)%nat) (ey:y<>(2*k+1)%nat)
    (eq:Z.land m (low (Z.of_nat x))=Z.land m (low (Z.of_nat y))) : x=y.
Proof.
  apply one;try assumption. exact (keys _ _ (hit_label x k hx) (hit_label y k hy) eq).
Qed.
