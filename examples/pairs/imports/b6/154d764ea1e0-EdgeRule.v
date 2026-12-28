(* A complete decision at the borderline v=2a+1. When the forecast
   digit flips, one compatible target is absent two places later. *)
From Stdlib Require Import Arith PeanoNat ZArith Lia.
Require Import PublicCounter TwinLag OddSpacing AddressSum NextSlope.
Require TriggerDigits.

Definition border a := 2*a+1.
Definition marked k m n :=
  TriggerDigits.contains (n+pow m-1) (k-block m).
Definition preserves k m a n :=
  forall b y,border a<=b ->
   count k m a n b (Z.of_nat y)=pow (border a-a)*matches k (border a) (Z.of_nat y) n.
Definition missing k a n := (row n (S k)+unit (S (border a)))%Z.

Lemma control m k n (A:block m<=k) : quiet k m n <-> ~marked k m n.
Proof.
  unfold marked,quiet. rewrite <- (TriggerDigits.marker_iff _ _ _ A).
  pose proof (Z.mod_pos_bound (marker m k n) 2 ltac:(lia)). lia.
Qed.

Lemma odd_obstruction (t:nat) (s r w:Z) :
   (Z.of_nat t*(2*s+1)+2*Z.of_nat (t/2)*(2*r+1)<>4*w+2)%Z.
Proof.
  pose proof (Nat.div_mod t 2 ltac:(lia)) as T. pose proof (Nat.mod_upper_bound t 2 ltac:(lia)).
  destruct (Nat.eq_dec (t mod 2) 0).
  - replace (Z.of_nat t) with (2*Z.of_nat (t/2))%Z by lia.
    replace (2*Z.of_nat (t/2)*(2*s+1)+2*Z.of_nat (t/2)*(2*r+1))%Z
      with (4*(Z.of_nat (t/2)*(s+r+1)))%Z by ring. lia.
  - replace (Z.of_nat t) with (2*Z.of_nat (t/2)+1)%Z by lia.
    replace ((2*Z.of_nat (t/2)+1)*(2*s+1)+2*Z.of_nat (t/2)*(2*r+1))%Z
      with (4*(Z.of_nat (t/2)*(s+r+1))+2*s+1)%Z by ring. lia.
Qed.

Theorem absent k m a n (A:block m<=k) (L:k<2*block m)
    (D:order (border a) (slope k m a n)) (B:marked k m n) t :
    matches k (border a+2) (missing k a n) (n+stride m a*t)=0.
Proof.
  unfold matches,score. destruct (low _ _) eqn:E;[exfalso|reflexivity].
  apply low_spec in E as [y Y]. unfold missing in Y.
  destruct D as [s S0].
  apply (proj2 (TriggerDigits.marker_iff _ _ _ A)) in B.
  pose proof (Z.div_mod (marker m k n) 2 ltac:(lia)) as M. rewrite B in M.
  destruct (direct m a n k t L) as [z Z].
  unfold difference,forecast,correction,modbit in Z.
  change (step (stride m a) row n (S k)) with (slope k m a n) in Z.
  rewrite scale_ok in Z. replace (2*a+2) with (S (border a)) in Z by (unfold border;lia).
  replace (border a+2) with (S (S (border a))) in Y by lia.
  rewrite (unit_step (S (border a))),!(unit_step (border a)) in Y.
  rewrite unit_step, S0, M in Z.
  apply (odd_obstruction t s (marker m k n/2)%Z (y-z)%Z).
  apply (proj1 (Z.mul_cancel_l _ _ (unit (border a)) ltac:(pose proof (positive (border a));lia))).
  nia.
Qed.

Theorem exact_rule k m a n (A:block m<=k) (L:k<2*block m)
    (D:order (border a) (slope k m a n)) :
    preserves k m a n <-> ~marked k m n.
Proof.
  split.
  - intros H B. set (y:=missing k a n).
    assert (P:(0<=y)%Z).
    { unfold y,missing. rewrite ShiftedRow.read_row. pose proof (positive (S (border a)));lia. }
    specialize (H (border a+2) (Z.to_nat y) ltac:(lia)). rewrite Z2Nat.id in H by exact P.
    assert (T:matches k (border a) y n=1).
    { unfold matches,score,y,missing.
      assert (V:low (border a) (row n (S k)-(row n (S k)+unit (S (border a))))=true).
      { apply low_spec. exists (-2)%Z. rewrite unit_step. ring. }
      now rewrite V. }
    rewrite T in H. unfold count in H.
    rewrite (uniform _ (fun t=>matches k (border a+2) y (n+stride m a*t)) 0
      (absent _ _ _ _ A L D B)) in H. pose proof (power (border a-a));lia.
  - intros N b y P. apply contribution;[assumption| |assumption].
    change (a<=2*a+1 /\ margin k m a n (border a) /\ order (border a) (slope k m a n)).
    split;[lia|split;[right;split;[reflexivity|now apply control]|assumption]].
Qed.
