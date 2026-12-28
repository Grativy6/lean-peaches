(* Room A. Start with Room B's signed Pascal row in #092.
   We need all columns up to the next power of two. The lower term now
   moves, and its two copies at depth zero must cancel together. *)
From Stdlib Require Import List ZArith PeanoNat Arith Lia.
Require Import PublicCounter.
Require RowScale FlatRoster OddArithmetic.
Open Scope nat_scope.

Lemma read_row n k : row n (S k) = Z.of_nat (RowScale.ways n k).
Proof.
  revert k. induction n as [|n ih];intros k.
  - induction k;[reflexivity|].
    cbn [RowScale.ways]. rewrite FlatRoster.out,Nat.add_0_r by lia. exact IHk.
  - destruct k;[apply row1|].
    change ((row n (S (S k))+row n (S k))%Z=Z.of_nat (RowScale.ways (S n) (S k))).
    rewrite RowScale.legal,!ih,Nat2Z.inj_add. ring.
Qed.

Definition pascal (f:vector) :=
 (forall n, f n O=0%Z) /\
 forall n k, f (S n) (S k)=(f n (S k)+f n k)%Z.
Definition through top (f:vector) (u:Z) :=
 forall n k, k<=top -> exists q:Z, f n k=(q*u)%Z.

(* Generalize PublicCounter.hop by carrying the column ceiling. *)
Lemma hops top f u : pascal f -> through top f u ->
 forall j n k,k<=top -> exists q:Z,
   (f (n+pow j)%nat k - f n k - f n (k-pow j)%nat = q * (2*u))%Z.
Proof.
  intros [base add] div. induction j; intros n k l.
  - exists 0%Z. replace (n+pow 0) with (S n) by (unfold pow;cbn;lia).
    replace (pow 0) with 1 by reflexivity.
    destruct k; [rewrite !base;ring|].
    replace (S k-1) with k by lia. rewrite add. ring.
  - destruct (IHj n k l) as [a p].
    destruct (IHj (n+pow j) k l) as [b t].
    destruct (IHj n (k-pow j) ltac:(lia)) as [c s].
    destruct (div n (k-pow j) ltac:(lia)) as [d e].
    exists (a+b+c+d)%Z.
    assert (times:pow (S j)=pow j+pow j) by (unfold pow;rewrite Nat.pow_succ_r';lia).
    replace (n+pow (S j)) with (n+pow j+pow j) by lia.
    replace (k-pow (S j)) with (k-pow j-pow j) by lia. nia.
Qed.

Lemma init : pascal row.
Proof. split;[apply row0|intros;reflexivity]. Qed.

Definition error (m b:nat) : vector := fun n j =>
  (row (n+pow (m+b))%nat j - row n j - row n (j-pow m)%nat * unit b)%Z.

Lemma error_ok m b : pascal (error m b).
Proof.
  split.
  - intro n. unfold error. cbn [Nat.sub]. rewrite !row0. ring.
  - intros n k. unfold error.
    replace (S n+pow (m+b)) with (S (n+pow (m+b))) by lia.
    rewrite !(proj2 init).
    destruct (le_dec (pow m) k).
    + replace (S k-pow m) with (S (k-pow m)) by lia. rewrite (proj2 init);ring.
    + replace (S k-pow m) with 0 by lia. replace (k-pow m) with 0 by lia.
      rewrite !row0. ring.
Qed.

Lemma more m b : pow (m+S b)=pow (m+b)+pow (m+b).
Proof. rewrite Nat.add_succ_r;unfold pow;rewrite Nat.pow_succ_r';lia. Qed.

Lemma low_error m b n k : k<=2*pow m ->
 (error m b n (k-pow m)%nat = row (n+pow (m+b))%nat (k-pow m)%nat-row n (k-pow m)%nat)%Z.
Proof.
  intro L. unfold error. replace (k-pow m-pow m) with O by lia. rewrite row0; ring.
Qed.

Lemma pair_error m b n k : k<=2*pow m ->
 (error m (S b) n k = error m b (n+pow (m+b))%nat k + error m b n k
          + error m b n (k-pow m)%nat*unit b)%Z.
Proof.
  intro L. rewrite low_error by exact L. unfold error. rewrite more,unit_step,Nat.add_assoc. ring.
Qed.

Lemma carry_error m b n k (L:k<=2*pow m)
    (D:through (2*pow m) (error m b) (unit (S b))) :
  exists r:Z, (error m b n (k-pow (m+b))%nat+error m b n (k-pow m)%nat*unit b
    = r*unit (S (S b)))%Z.
Proof.
  destruct (D n (k-pow m) ltac:(lia)) as [z E].
  destruct b as [|b].
  - rewrite Nat.add_0_r,E. exists z. change (z*2+z*2*1=z*4)%Z. ring.
  - replace (k-pow (m+S b)) with O.
    + assert (J:error m (S b) n O=0%Z) by apply error_ok.
      rewrite J,E. exists (z*unit b)%Z. rewrite !unit_step. ring.
    + rewrite more. assert (pow m<=pow (m+b)) by (unfold pow;apply Nat.pow_le_mono_r;lia). lia.
Qed.

Theorem lift m b : through (2*pow m) (error m b) (unit (S b)).
Proof.
  induction b as [|b ih]; intros n k L.
  - destruct (hops _ row 1%Z init ltac:(intros i a _;exists (row i a);ring) m n k L) as [q H].
    exists q. unfold error. rewrite Nat.add_0_r. change (unit 0) with 1%Z.
    rewrite Z.mul_1_r. exact H.
  - destruct (hops _ _ _ (error_ok m b) ih (m+b) n k L) as [q Q].
    destruct (ih n k L) as [p P]. destruct (carry_error m b n k L ih) as [r R].
    exists (p+q+r)%Z. rewrite pair_error by exact L. rewrite unit_step in R |- *. nia.
Qed.

Lemma odd_column m j (L:0<j<=pow m) x :
    exists a:Z, (row (x*pow m)%nat j=2*a+1)%Z.
Proof.
  induction x as [|x [a A]].
  - destruct j;[lia|exists 0%Z;reflexivity].
  - destruct (lift m 0 (x*pow m) j ltac:(lia)) as [q Q].
    unfold error in Q. rewrite Nat.add_0_r in Q.
    replace (j-pow m) with 0 in Q by lia. rewrite row0 in Q.
    change (unit 1) with 2%Z in Q.
    exists (a+q)%Z. rewrite Nat.mul_succ_l. nia.
Qed.

Lemma moving m k b n (L:pow m<=k<2*pow m) (M:Nat.divide (pow m) n) :
  exists a:Z, (row (n+pow (m+b))%nat (S k)-row n (S k)=(2*a+1)*unit b)%Z.
Proof.
  destruct M as [x ->]. destruct (odd_column m (S k-pow m) ltac:(lia) x) as [v V].
  destruct (lift m b (x*pow m) (S k) ltac:(lia)) as [q Q].
  unfold error in Q. rewrite V,unit_step in Q. exists (v+q)%Z. nia.
Qed.

(* The first multiple in any interval of this length. *)
Lemma multiple m u : exists n, u<=n<u+pow m /\ Nat.divide (pow m) n.
Proof.
  pose proof (power m) as P. set (w:=u+pow m-1).
  exists (pow m*(w/pow m)). split.
  - pose proof (Nat.div_mod w (pow m) ltac:(lia)) as D.
    pose proof (Nat.mod_upper_bound w (pow m) ltac:(lia)) as K. unfold w in *. lia.
  - apply Nat.divide_factor_l.
Qed.

Theorem available m k u b (target:Z) (L:pow m<=k<2*pow m) :
   exists n, u<=n<u+pow (m+b) /\ Nat.divide (pow m) n /\
     (unit b|row n (S k)-target)%Z.
Proof.
  induction b as [|b (n&A&M&c&C)].
  - rewrite Nat.add_0_r. destruct (multiple m u) as [n [A M]]. exists n.
    split;[assumption|split;[assumption|apply Z.divide_1_l]].
  - rewrite more,unit_step. destruct (Z.eq_dec (c mod 2) 0) as [E|E].
    + exists n. split;[lia|split;[assumption|]].
      apply Z.mod_divide in E;try lia. destruct E as [a ->]. exists a;nia.
    + exists (n+pow (m+b)). split;[lia|split].
      * apply Nat.divide_add_r;[exact M|exact (OddArithmetic.big_dvd m (m+b) ltac:(lia))].
      * destruct (moving m k b n L M) as [a Q].
        pose proof (Z.div_mod c 2 ltac:(lia)). pose proof (Z.mod_pos_bound c 2 ltac:(lia)).
        replace c with (2*(c/2)+1)%Z in C by lia.
        exists (a+c/2+1)%Z. nia.
Qed.

Definition span_at k b := pow (Nat.log2 k+b).
Lemma top k : 0<k -> pow (Nat.log2 k)<=k<2*pow (Nat.log2 k).
Proof. intro L. pose proof (Nat.log2_spec k L) as E. rewrite Nat.pow_succ_r' in E. exact E. Qed.

Lemma period_row k n b (L:0<k) :
  (unit b | row (n+span_at k b)%nat (S k)-row n (S k))%Z.
Proof.
  pose proof (top k L) as T.
  destruct (lift (Nat.log2 k) b n (S k) ltac:(lia)) as [q Q].
  unfold error in Q. rewrite unit_step in Q.
  exists (row n (S k-pow (Nat.log2 k))%nat+2*q)%Z. unfold span_at. nia.
Qed.

Lemma coarser k u b (L:0<k) :
  (unit b|row (u+span_at k b)%nat (S k))%Z <-> (unit b|row u (S k))%Z.
Proof.
  destruct (period_row k u b L) as [a D]. split;intros [z Z].
  - exists (z-a)%Z;nia.
  - exists (z+a)%Z;nia.
Qed.

Theorem one_period k u b (L:0<k) :
  exists n, u<=n<u+span_at k b /\ (unit b | row n (S k))%Z.
Proof.
  destruct (available _ _ u b 0%Z (top k L)) as [n [A [_ C]]].
  rewrite Z.sub_0_r in C. now exists n.
Qed.
