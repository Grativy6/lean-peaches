(* Room A. Double a sample spacing while following either child.
   At depth 2a+1 the old guarantee ends. The omitted digit in #093
   decides exactly which of those slopes can still be used. *)
From Stdlib Require Import Arith ZArith PeanoNat Lia.
Require Import PublicCounter TwinLag OddSpacing AddressSum.

Definition slope k m a n := step (stride m a) row n (S k).
Definition quiet k m n := (marker m k n mod 2=0)%Z.
Definition margin k m a n v :=
   v<=2*a \/ (v=2*a+1 /\ quiet k m n).
Definition ready k m a n v :=
   a<=v /\ margin k m a n v /\ order v (slope k m a n).

Lemma raise k m a n v (D:order v (slope k m a n)) :
   order (S v) (slope k m (S a) n) <->
   (unit (v+2)|curve m a n (S k))%Z.
Proof.
  destruct D as [x X].
  assert (H:slope k m (S a) n=(2*slope k m a n+curve m a n (S k))%Z).
  { unfold slope,curve,step,stride. rewrite ShiftedRow.more,Nat.add_assoc. ring. }
  replace (v+2) with (S (S v)) by lia.
  unfold order. rewrite H,X,!unit_step. split;intros [y Y].
  - exists (y-x)%Z. nia.
  - exists (x+y)%Z. nia.
Qed.

Lemma boundary k m a n (L:k<2*block m) (D:order (2*a+1) (slope k m a n)) :
   order (S (2*a+1)) (slope k m (S a) n) <-> quiet k m n.
Proof.
  rewrite (raise _ _ _ _ _ D). unfold quiet.
  replace (2*a+1+2) with (2*a+3) by lia. rewrite <-modbit_ok,Z.mod_divide by lia.
  destruct (curve_bit m a n k L) as [x X]. unfold modbit in X|-*.
  assert (P:(0<scale a)%Z) by (rewrite scale_ok;apply positive).
  split;intros [y Y].
  - exists (y-x)%Z. apply (proj1 (Z.mul_cancel_l _ _ (scale a) ltac:(lia))). nia.
  - exists (x+y)%Z. rewrite Y in X. nia.
Qed.

Lemma small_curve k m a n v t (L:k<2*block m) (M:margin k m a n v) :
  (unit (v+2)|curve m a (n+stride m a*t)%nat (S k))%Z.
Proof.
  set (z:=curve m a (n+stride m a*t) (S k)).
  pose proof (curve_at m a n k t L) as D.
  rewrite modbit_ok,scale_ok in D. fold z in D.
  replace z with ((z-unit (2*a+2)*marker m k n)+unit (2*a+2)*marker m k n)%Z by ring.
  apply Z.divide_add_r.
  - eapply Z.divide_trans;[apply (shrink _ (2*a+3));unfold margin in M;lia|exact D].
  - destruct M as [B|[E Q]].
    + apply Z.divide_mul_l. apply shrink. lia.
    + unfold quiet in Q. apply Z.mod_divide in Q;[|lia]. destruct Q as [r R].
      replace (v+2) with (S (2*a+2)) by lia. rewrite unit_step,R. exists r. ring.
Qed.

Lemma children_ready k m a n v (L:k<2*block m) (R:ready k m a n v) :
  ready k m (S a) n (S v) /\ ready k m (S a) (n+stride m a) (S v).
Proof.
  destruct R as [J [M D]]. assert (V:S v<=2*S a) by (unfold margin in M;lia).
  pose proof (small_curve k m a n v 0 L M) as G. rewrite Nat.mul_0_r,Nat.add_0_r in G.
  split;split;[lia| |lia|];split;try (left;exact V).
  - now apply (raise _ _ _ _ _ D).
  - assert (E:order v (slope k m a (n+stride m a))).
    { destruct D as [x X]. destruct G as [y Y].
      replace (v+2) with (S (S v)) in Y by lia. rewrite !unit_step in Y.
      exists (x+2*y)%Z. unfold curve,slope,step in *. nia. }
    apply (raise _ _ _ _ _ E). pose proof (small_curve k m a n v 1 L M) as S1.
    now rewrite Nat.mul_1_r in S1.
Qed.

Lemma line k m a n v t (L:k<2*block m) (B:v<=2*a+2)
    (S0:(unit v | slope k m a n)%Z) :
    (unit v|row (n+stride m a*t)%nat (S k)-row n (S k))%Z.
Proof.
  pose proof (guaranteed m a n k t 0 v L B) as E.
  unfold fits,difference,space,forecast in E. rewrite Nat.mul_1_r in E.
  destruct E as [x X]. destruct S0 as [z Z]. unfold slope in Z.
  exists (x+Z.of_nat t*z)%Z. rewrite Z in X. nia.
Qed.

Lemma reject k m a n v b y (L:k<2*block m) (B:v<=2*a+2) (U:v<=b)
    (S0:(unit v|slope k m a n)%Z) (D:low v (row n (S k)-y)=false) :
    count k m a n b y=0.
Proof.
  unfold count. rewrite <- (Nat.mul_0_r (pow (b-a))). apply uniform. intro t.
  unfold matches,score. destruct (low b _) eqn:Z;[|reflexivity].
  apply low_spec in Z. exfalso. apply Bool.not_true_iff_false in D. apply D,low_spec.
  pose proof (line k m a n v t L B S0) as R.
  replace (row n (S k)-y)%Z with
    ((row (n+stride m a*t)%nat (S k)-y)-(row (n+stride m a*t)%nat (S k)-row n (S k)))%Z by ring.
  apply Z.divide_sub_r;[eapply Z.divide_trans;[apply (shrink _ b U)|exact Z]|exact R].
Qed.

Theorem contribution k m (L:k<2*block m) a n v b y
    (R:ready k m a n v) (U:v<=b) :
   count k m a n b y = pow (v-a)*matches k v y n.
Proof.
  remember (b-v) as d eqn:E. revert a n v b R U E.
  induction d as [|d ih]; intros a n v b R U E.
  - replace b with v by lia. unfold count. apply uniform. intro t. unfold matches,score.
    apply (f_equal (fun b:bool=>if b then 1 else 0)). apply low_move.
    replace (row (n+stride m a*t)%nat (S k)-y-(row n (S k)-y))%Z with
       (row (n+stride m a*t)%nat (S k)-row n (S k))%Z by ring.
    destruct R as [J [M [x X]]]. apply line;[assumption|unfold margin in M;lia|].
    exists (2*x+1)%Z;assumption.
  - destruct (children_ready _ _ _ _ _ L R) as [R0 R1].
    rewrite divide by (unfold ready in R;lia).
    rewrite (ih (S a) n (S v) b R0 ltac:(lia) ltac:(lia)),
            (ih (S a) (n+stride m a) (S v) b R1 ltac:(lia) ltac:(lia)).
    cbn [Nat.sub]. rewrite <- Nat.mul_add_distr_l. f_equal.
    unfold matches. replace (row (n+stride m a)%nat (S k)-y)%Z with
      (row n (S k)-y+slope k m a n)%Z by (unfold slope,step;ring).
    apply together. exact (proj2 (proj2 R)).
Qed.
