(* Half of any even meter's exact period. Use only the odd part of
   the period and the single binary response in Room A's #083. *)
From Stdlib Require Import Arith PeanoNat Lia ZArith.
Require Import Columns PrimeLoad TurnLength LastFactor LateTie.
Require PublicCounter ShiftedRow WorstStart OddArithmetic.
Module R := ShiftedRow.
Module C := PublicCounter.

Definition head k := C.pow (Nat.log2 k).
Definition rest k := k-head k.
Definition move m k := period m k/2.

Lemma next m k d v n (A:agrees m k d (n+v)) :
    agrees m k (v+d) n <-> agrees m k v n.
Proof.
  unfold agrees,diff in *. rewrite !modulo in *. now rewrite Nat.add_assoc,A.
Qed.
Lemma power_shift k b d (K:0<k) (D:Nat.divide (R.span_at k b) d) :
    forall n, agrees (C.pow b) k d n.
Proof.
  destruct D as [x ->]. induction x as [|x I];intro n.
  - rewrite Nat.mul_0_l. unfold agrees,diff. rewrite Nat.add_0_r,Z.sub_diag. apply Z.divide_0_r.
  - rewrite Nat.mul_succ_l.
    pose proof (R.period_row k (n+x*R.span_at k b) b K) as G. rewrite !R.read_row in G.
    exact (proj2 (next (C.pow b) k (R.span_at k b) (x*R.span_at k b) n G) (I n)).
Qed.

Lemma halves_ok w v z (P:0<v) (C0:Nat.gcd w v=1) :
    (Z.of_nat w|z)%Z -> (Z.of_nat v|z)%Z -> (Z.of_nat (w*v)|z)%Z.
Proof.
  destruct (Nat.gcd_bezout_pos v w P) as (a&b&E).
  rewrite Nat.gcd_comm,C0 in E. apply (f_equal Z.of_nat) in E.
  rewrite Nat2Z.inj_mul,Nat2Z.inj_add,Nat2Z.inj_mul in E.
  change (Z.of_nat 1) with 1%Z in E.
  intros [x X] [y Y]. exists (x*Z.of_nat a-y*Z.of_nat b)%Z. rewrite Nat2Z.inj_mul.
  replace ((x*Z.of_nat a-y*Z.of_nat b)* (Z.of_nat w*Z.of_nat v))%Z with
    ((x*Z.of_nat w)*(Z.of_nat a*Z.of_nat v)-(y*Z.of_nat v)*(Z.of_nat b*Z.of_nat w))%Z by ring.
  rewrite <-X,<-Y,E. ring.
Qed.
Lemma hidden m k d n w (S0:Nat.divide w m) (A:agrees m k d n) : agrees w k d n.
Proof.
  unfold agrees in *. eapply Z.divide_trans;[|exact A].
  destruct S0 as [q Q]. rewrite Q,Nat2Z.inj_mul. exists (Z.of_nat q);reflexivity.
Qed.

Lemma odd_part m k w (K:0<k) (M:0<m) (W:Nat.divide (2*w) m) (O:w mod 2=1) :
   forall n,agrees w k (move m k) n.
Proof.
  assert (P:0<w) by (destruct W;nia).
  assert (C0:Nat.gcd (period w k) 2=1).
  { rewrite Nat.gcd_comm. destruct (proj2 D.prime2 _ (Nat.gcd_divide_l 2 (period w k))) as [G|G].
    - exact G.
    - pose proof (Nat.gcd_divide_r 2 (period w k)) as T. rewrite G in T.
      apply (prime_in_period w k 2 K D.prime2) in T. apply Nat.Lcm0.mod_divide in T. lia. }
  assert (H:Nat.divide (period w k) (period m k)).
  { apply (proj1 (tail_test w k _ 0)). intros x _.
    apply (hidden m k _ _ w).
    - eapply Nat.divide_trans;[apply Nat.divide_factor_r|exact W].
    - exact (proj2 (tail_test m k _ 0) (Nat.divide_refl _) x ltac:(lia)). }
  assert (E:period m k=2*move m k).
  { assert (A:Nat.divide 2 (period m k)).
    { unfold period. rewrite (proj2 (Nat.eqb_neq k 0)) by lia.
      apply Nat.divide_mul_l. eapply Nat.divide_trans;[apply Nat.divide_factor_l|exact W]. }
    unfold move. apply Nat.Lcm0.mod_divide in A. pose proof (Nat.div_mod (period m k) 2 ltac:(lia)). lia. }
  rewrite E in H. pose proof (Nat.gauss _ _ _ H C0) as V.
  intro n. exact (proj2 (tail_test w k _ 0) V n ltac:(lia)).
Qed.

Lemma shape m k (M:0<m) (E:Nat.divide 2 m) (K:0<k) :
    exists b w t,m=C.pow (S b)*w /\ w mod 2=1 /\
      move m k=R.span_at k b+t*R.span_at k (S b).
Proof.
  destruct (OddArithmetic.twos m M) as [j [r J]].
  destruct j as [|b].
  { change (m=1*(2*r+1)) in J. destruct E. lia. }
  set (w:=2*r+1). change (m=C.pow (S b)*w) in J.
  assert (W:Nat.divide (2*w) m) by (exists (C.pow b);rewrite J;change (C.pow (S b)) with (2*C.pow b);ring).
  assert (O:w mod 2=1).
  { unfold w. symmetry. apply Nat.mod_unique with (q:=r);lia. }
  assert (B:Nat.divide (R.span_at k b) (move m k)).
  { assert (I:Nat.divide (C.pow (Nat.log2 k)) (extra m k)).
    { pose proof (proj1 (prime_bill m k (extra m k) K) (Nat.divide_refl _)) as T.
      exact (T 2 (Nat.log2 k) D.prime2 E (proj1 (R.top k K))). }
    destruct I as [a A]. unfold R.span_at,C.pow,move,period.
    rewrite (proj2 (Nat.eqb_neq k 0)) by lia.
    rewrite A,J. unfold C.pow. rewrite Nat.pow_add_r,Nat.pow_succ_r'.
    exists (w*a). replace (2*2^b*w*(a*2^Nat.log2 k)) with (w*a*(2^Nat.log2 k*2^b)*2) by ring.
    now rewrite Nat.div_mul. }
  assert (C0:~Nat.divide (R.span_at k (S b)) (move m k)).
  { intro I.
    assert (U:Nat.divide (period m k) (move m k)).
    { apply (proj1 (tail_test m k _ 0)). intros n _.
      pose proof (odd_part _ _ _ K M W O n) as D.
      pose proof (power_shift k (S b) _ K I n) as F0.
      unfold agrees. rewrite J at 1. apply halves_ok;try assumption.
      - rewrite J in M. nia.
      - rewrite Nat.gcd_comm. exact (RowScale.odd_coprime (S b) r). }
    pose proof (period_pos m k M) as Q.
    assert (Y:2<=period m k).
    { unfold period. rewrite (proj2 (Nat.eqb_neq k 0)) by lia.
      pose proof (extra_pos m k K). destruct E;nia. }
    unfold move in U. pose proof (Nat.div_mod (period m k) 2 ltac:(lia)).
    pose proof (Nat.mod_upper_bound (period m k) 2 ltac:(lia)).
    pose proof (Nat.divide_pos_le (period m k) (period m k/2) ltac:(lia) U). lia. }
  destruct B as [z Z].
  assert (H:z mod 2<>0).
  { intro H. apply Nat.Lcm0.mod_divide in H as [t T]. apply C0.
    exists t. unfold R.span_at in *. rewrite R.more,Z,T;ring. }
  pose proof (Nat.div_mod z 2 ltac:(lia)). pose proof (Nat.mod_upper_bound z 2 ltac:(lia)).
  exists b,w,(z/2). split;[exact J|split;[assumption|]].
  rewrite Z. unfold R.span_at. rewrite R.more.
  replace z with (2*(z/2)+1) at 1 by lia. ring.
Qed.

Lemma low_half k b n (K:0<k) :
   agrees (C.pow (S b)) k (R.span_at k b) n <->
    Sums n (rest k) mod 2=0.
Proof.
  destruct (R.top k K) as [L H].
  destruct (R.lift (Nat.log2 k) b n (S k) ltac:(lia)) as [q Q].
  unfold R.error in Q. replace (S k-C.pow (Nat.log2 k)) with (S (rest k))
      in Q by (unfold rest,head;lia).
  rewrite !R.read_row,C.unit_step in Q.
  unfold agrees,diff,R.span_at. change (Z.of_nat (C.pow (S b))) with (C.unit (S b)).
  rewrite C.unit_step,Nat.Lcm0.mod_divide,cast_div. unfold Sums.
  change (Z.of_nat 0) with 0%Z. change (Z.of_nat 2) with 2%Z. rewrite Z.sub_0_r.
  split;intros [r R].
  - exists (r-q)%Z. apply (proj1 (Z.mul_cancel_r _ _ (C.unit b) ltac:(pose proof (C.positive b);lia))). nia.
  - exists (r+q)%Z. rewrite R in Q;nia.
Qed.

Theorem detects m k n (M:0<m) (E:Nat.divide 2 m) (K:0<k) :
    agrees m k (move m k) n <-> Sums n (rest k) mod 2=0.
Proof.
  destruct (shape _ _ M E K) as (b&w&t&J&O&G).
  assert (P:0<w) by nia.
  assert (C0:Nat.gcd (C.pow (S b)) w=1).
  { rewrite Nat.gcd_comm. replace w with (2*(w/2)+1) at 1
       by (pose proof (Nat.div_mod w 2 ltac:(lia));lia).
    apply RowScale.odd_coprime. }
  assert (W:Nat.divide (2*w) m) by (exists (C.pow b);rewrite J;change (C.pow (S b)) with (2*C.pow b);ring).
  assert (same:agrees m k (move m k) n <-> agrees (C.pow (S b)) k (move m k) n).
  { split.
    - apply hidden. rewrite J. apply Nat.divide_factor_l.
    - intro T. unfold agrees. rewrite J at 1.
      apply halves_ok;[assumption|assumption|exact T|exact (odd_part _ _ _ K M W O n)]. }
  rewrite same,G. pose proof (power_shift k (S b) (t*R.span_at k (S b)) K
     (Nat.divide_factor_r _ _) (n+R.span_at k b)) as Z.
  rewrite (next _ _ _ _ _ Z). apply low_half;assumption.
Qed.

Theorem longest m k t (M:0<m) (E:Nat.divide 2 m) (K:0<k) :
   (exists n,window m k (move m k) n t) <-> t<=rest k.
Proof.
  split.
  - intros [n H]. destruct (WorstStart.odd_within n (rest k)) as (i&I&J).
    destruct (le_dec t (rest k));[assumption|exfalso].
    pose proof (proj1 (detects m k (n+i) M E K) (H i ltac:(lia))) as D.
    rewrite R.read_row in J. unfold Sums in D. apply (f_equal Z.of_nat) in D.
    rewrite Nat2Z.inj_mod in D. change (Z.of_nat 2) with 2%Z in D. lia.
  - intro U. exists 1. intros i I. apply (detects _ _ _ M E K).
    rewrite saturated by lia. apply Nat.Lcm0.mod_divide. exact (D.lowerPow 2 1 (1+i) ltac:(lia)).
Qed.

Theorem seventeen m n (M:0<m) (E:Nat.divide 2 m) :
   agrees m 17 (move m 17) n <-> n mod 2=1.
Proof.
  rewrite (detects m 17 n M E ltac:(lia)). change (rest 17) with 1. rewrite slope1.
  pose proof (Nat.div_mod n 2 ltac:(lia)). pose proof (Nat.mod_upper_bound n 2 ltac:(lia)).
  pose proof (Nat.div_mod (n+1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (n+1) 2 ltac:(lia)). lia.
Qed.
