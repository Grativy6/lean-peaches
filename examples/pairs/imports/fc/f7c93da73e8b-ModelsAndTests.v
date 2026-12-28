(* Resolve a 2-adic model at precisely the depth the client asks for.
   Natural rows and natural count values use nonnegative integers. *)
From Stdlib Require Import Arith ZArith List Lia Sorting.Permutation.
Require Import PolynomialRows SplitRows MeterForm LastNode CellLaw DeepCells CounterAmounts.
Require RowScale ShortPrice.
Import ListNotations.
Local Open Scope Z_scope.

Definition count k x := Z.of_nat (RowScale.ways (Z.to_nat x) k).
Definition rising f := forall x y,0<=x -> x<=y -> 0<=f x<=f y.
Definition model k f :=
  rising f /\ exists P, family k P /\ forall b x, 0<=x -> deep b (P b x-fact k*f x).
Definition known xs := forall i,In i xs -> 0<=i.
Definition unit_at k w := exists q,fact k=bits w*(2*q+1).
Definition ask w xs i := (price xs i-w)%nat.
Definition ready k w xs :=
   unit_at k w /\ NoDup xs /\ length xs=k /\ known xs /\
   forall i,In i xs -> deep (ask w xs i) (count k i).
Definition reads k xs t f := forall i,In i xs -> deep (t i) (f i-count k i).
Definition supported k xs t b := forall f, model k f -> reads k xs t f ->
  forall i,In i xs -> exists n,0<=n /\ near i n (radius i xs) /\ deep b (f n).

Lemma truthful k x (lo:0<=x) : poly k x=fact k*count k x.
Proof.
  unfold count;rewrite <-poly_eq. now rewrite Z2Nat.id by lia.
Qed.
Lemma ordered k : rising (count k).
Proof.
  intros x y pos le. unfold count;pose proof (ShortPrice.grows (Z.to_nat x)
    (Z.to_nat y) k ltac:(lia));lia.
Qed.
Lemma clear k w n z (scale:unit_at k w) :
    deep (w+n) (fact k*z) <-> deep n z.
Proof.
  destruct scale as [q eq];rewrite eq. split.
  - intro h;apply (discard _ q). apply (down_scale _ w).
    rewrite Z.mul_assoc;exact h.
  - intro h;rewrite <-Z.mul_assoc. apply add_scale,Z.divide_mul_r;exact h.
Qed.
Lemma base k w (scale:unit_at k w) x (pos:0<=x) : deep w (poly k x).
Proof. rewrite truthful by assumption. destruct scale as [q ->];rewrite <-Z.mul_assoc;apply Z.divide_factor_l. Qed.
Lemma whole k w xs (h:ready k w xs) : good (poly k) xs.
Proof.
  destruct h as [unit [nd [size [points see]]]]. split;[assumption|split].
  - rewrite size;eapply of_grade;apply monic.
  - intros i hi. rewrite truthful by exact (points i hi).
    eapply falls;[|exact (proj2 (clear k w _ _ unit) (see i hi))].
    unfold ask;lia.
Qed.
Lemma exact_price k w xs (h:ready k w xs) i (hi:In i xs) :
    (w+ask w xs i=price xs i)%nat.
Proof.
  pose proof h as E;destruct h as [unit [nd [size [points see]]]].
  pose proof (footing _ _ _ _ (whole _ _ _ E) hi (points i hi) (base k w unit)).
  unfold ask;lia.
Qed.
Lemma cell k w xs (h:ready k w xs) i (hi:In i xs) n (pos:0<=n)
    (on:near i n (radius i xs)) : deep (ask w xs i) (count k n).
Proof.
  apply (proj1 (clear k w _ _ (proj1 h))).
  rewrite (exact_price _ _ _ h _ hi),<-truthful by assumption.
  exact (full_class _ _ _ _ (whole _ _ _ h) hi on).
Qed.

Lemma plus d x y (a:deep d x) (b:deep d y) : deep d (x+y).
Proof. now apply Z.divide_add_r. Qed.
Lemma read_ok d x y (a:deep d (x-y)) (b:deep d y) : deep d x.
Proof. replace x with ((x-y)+y) by ring;now apply plus. Qed.

Theorem enough k w xs t B (h:ready k w xs)
    (late:forall i,In i xs -> (ask w xs i<=B)%nat)
    (tally:forall i,In i xs -> (ask w xs i<=t i)%nat) : supported k xs t B.
Proof.
  intros f [_ [P [shape matchP]]] same i hi.
  pose proof h as E;destruct h as [unit [nd [size [points see]]]].
  set (D:=(w+B)%nat).
  assert (valid:good (P D) xs).
  { split;[exact nd|split;[rewrite size;exact (layer _ _ shape D)|]].
    intros j hj. rewrite <-(exact_price _ _ _ E _ hj).
    apply (read_ok _ _ (fact k*f j)).
    - eapply falls;[|exact (matchP D _ (points j hj))]. unfold D;specialize (late j hj);lia.
    - apply (proj2 (clear _ _ _ _ unit)). apply (read_ok _ _ (count k j));
        [exact (falls _ _ _ (tally j hj) (same j hj))|exact (see j hj)]. }
  destruct (beyond _ _ _ D valid hi (points i hi)) as [n [ge [on paid]]].
  assert (pos:0<=n) by (pose proof (points i hi);lia).
  exists n;split;[assumption|split;[assumption|]].
  apply (proj1 (clear _ _ _ _ unit)).
  replace (fact k*f n) with (P D n-(P D n-fact k*f n)) by ring.
  exact (high_both D _ _ paid (matchP D n pos)).
Qed.
