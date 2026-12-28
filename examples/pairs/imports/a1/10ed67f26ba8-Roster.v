(* Room A. Use binary addresses for the finite calculation and keep
   ordinary natural numbers for the restart contract. *)
From Stdlib Require Import Arith PeanoNat List Sorting.Permutation ZArith Lia.
Require Import PriceKit.
Require PublicCounter ShiftedRow BinaryRows.

Definition exact k b d y (xs:list Z) :=
  NoDup xs /\ forall x,In x xs <->
    exists n,shows k b y n /\ Z.of_nat (n mod span k d)=x.
Definition base k b := BinaryRows.tree k 0%Z b.
Definition twice k b := BinaryRows.extend k b (base k b).

Lemma distinct {X Y:Type} (f:X->Y) xs :
  NoDup xs -> (forall x y,In x xs->In y xs->f x=f y->x=y) -> NoDup (map f xs).
Proof.
  intros H. induction H as [|x xs N D ih];intro F;[constructor|].
  cbn [map]. constructor.
  - intros J. apply in_map_iff in J as [v [E I]]. apply N.
    now rewrite (F x v ltac:(now left) ltac:(now right) (eq_sym E)).
  - apply ih. intros. apply F;auto;now right.
Qed.

Lemma counted k b d y xs (P:0<k) : exact k b d y xs ->
   length (possible k b d y)=length xs.
Proof.
  intros [D E]. rewrite <- (length_map Z.to_nat xs).
  eapply same_length;[apply possible_spec;exact P|].
  split;[|split].
  - apply distinct;[exact D|]. intros x z I J K.
    apply E in I as (s&_&<-). apply E in J as (t&_&<-). lia.
  - intros n H. apply in_map_iff. exists (Z.of_nat (n mod span k d)).
    split;[apply Nat2Z.id|]. apply E. now exists n.
  - intros x I. apply in_map_iff in I as (v&<-&V).
    apply E in V as (n&N&<-). exists n. now rewrite Nat2Z.id.
Qed.

Lemma base_at k b (P:0<k) x : In x (base k b) <->
    exists n,x=Z.of_nat n /\ n<span k b /\ shows k b 0 n.
Proof.
  pose proof (BinaryRows.tree_spec k 0 b P x) as H. unfold base.
  change 0%Z with (Z.of_nat 0).
  rewrite H. unfold shows,reading,cap,span. rewrite Nat.Div0.mod_0_l.
  split;intros (n&E&L&N);exists n;split;[exact E| |exact E|].
  - split;[lia|]. apply BinaryRows.raw_nat in N. now apply Nat.Lcm0.mod_divide.
  - split;[lia|]. apply BinaryRows.raw_nat. now apply Nat.Lcm0.mod_divide.
Qed.
Lemma extend_distinct k b (P:0<k) : NoDup (base k b) -> NoDup (twice k b).
Proof.
  intro D. unfold twice,BinaryRows.extend. apply NoDup_app.
  - assumption.
  - apply distinct;[assumption|intros;lia].
  - intros x X V. apply in_map_iff in V as (z&<-&Z).
    apply (base_at k b P) in X as (n&E&L&_). apply (base_at k b P) in Z as (u&->&_&_).
    rewrite BinaryRows.period_nat in E. unfold span in L. lia.
Qed.
Lemma base_distinct k b (P:0<k) : NoDup (base k b).
Proof.
  induction b as [|b ih].
  - unfold base. cbn [BinaryRows.tree]. unfold BinaryRows.grid.
    apply distinct;[apply seq_NoDup|intros;lia].
  - unfold base. cbn [BinaryRows.tree]. apply NoDup_filter. now apply extend_distinct.
Qed.
Theorem before k b (P:0<k) : exact k b b 0 (base k b).
Proof.
  split;[now apply base_distinct|]. intro x. rewrite base_at by exact P.
  split.
  - intros (n&->&L&N). exists n. now rewrite Nat.mod_small.
  - intros (n&N&<-). exists (n mod span k b). split;[reflexivity|split].
    + apply Nat.mod_upper_bound. pose proof (span_pos k b);lia.
    + unfold shows in *. rewrite <-N. now apply stable;[|apply Nat.Div0.mod_mod].
Qed.

Lemma twice_at k b (P:0<k) x : In x (twice k b) <->
   exists n,x=Z.of_nat n /\ n<span k (S b) /\ shows k b 0 n.
Proof.
  unfold twice,BinaryRows.extend. rewrite in_app_iff,in_map_iff,span_step.
  rewrite (base_at k b P x), BinaryRows.period_nat.
  change (ShiftedRow.span_at k b) with (span k b).
  split.
  - intros [(n&E&L&N)|(z&E&J)].
    + exists n. split;[exact E|split;[lia|exact N]].
    + apply (base_at k b P) in J as (n&->&L&N). exists (n+span k b). split;[lia|].
      unfold shows. rewrite repeat by exact P. split;[lia|exact N].
  - intros (n&E&L&N). destruct (lt_dec n (span k b)) as [U|U].
    + left. now exists n.
    + right. exists (Z.of_nat (n-span k b)). split;[lia|]. apply (base_at k b P).
      exists (n-span k b). split;[reflexivity|split;[lia|]].
      unfold shows in *. rewrite <- (repeat k b P (n-span k b)).
      now replace (n-span k b+span k b) with n by lia.
Qed.

Theorem after k b (P:0<k) : exact k b (S b) 0 (twice k b).
Proof.
  split;[now apply extend_distinct,base_distinct|]. intro x. rewrite twice_at by exact P.
  split.
  - intros (n&->&L&N). exists n. now rewrite Nat.mod_small.
  - intros (n&N&<-). exists (n mod span k (S b)). split;[reflexivity|split].
    + apply Nat.mod_upper_bound;pose proof (span_pos k (S b));lia.
    + unfold shows in *. rewrite <-N. apply stable;[assumption|apply span_normal;lia].
Qed.

Definition reads k b y (n:Z) :=
  (BinaryRows.amount k n mod PolynomialRows.bits b =?
       Z.of_nat (y mod cap b))%Z.
Definition parent k b y x :=
  (reads k (S b) y x || reads k (S b) y (x+BinaryRows.period k b)%Z)%bool.

Lemma reads_at k b y n : reads k b y (Z.of_nat n)=true <-> shows k b y n.
Proof.
  unfold reads,shows,reading,cap. rewrite BinaryRows.exact_amount,BinaryRows.cast_pow.
  rewrite Z.eqb_eq,<-Nat2Z.inj_mod. lia.
Qed.
Lemma initial k b y n (Y:y mod cap b=0) :
    shows k (S b) y n -> shows k b 0 n.
Proof.
  unfold shows,reading,cap in *. rewrite Nat.Div0.mod_0_l.
  replace (PublicCounter.pow (S b)) with (PublicCounter.pow b*2)
    by (unfold PublicCounter.pow;rewrite Nat.pow_succ_r';lia).
  intro H. rewrite <- (Nat.Div0.mod_mod (BinaryRows.count n k) (PublicCounter.pow b)).
  assert (F:forall r,r mod (PublicCounter.pow b*2) mod PublicCounter.pow b=r mod PublicCounter.pow b).
  { intro r. rewrite Nat.Div0.mod_mul_r, (Nat.mul_comm (PublicCounter.pow b)),
      Nat.Div0.mod_add,Nat.Div0.mod_mod. reflexivity. }
  rewrite Nat.Div0.mod_mod,<- (F (BinaryRows.count n k)),H,F,Y. reflexivity.
Qed.

Theorem refine_public k b y (P:0<k) (Y:y mod cap b=0) :
    exact k (S b) (S b) y (filter (reads k (S b) y) (twice k b)).
Proof.
  split;[apply NoDup_filter,extend_distinct,base_distinct;assumption|].
  intro x. rewrite filter_In, twice_at by exact P. split.
  - intros [(n&->&L&_) V]. exists n. rewrite Nat.mod_small by exact L. split;[now apply reads_at|reflexivity].
  - intros (n&N&<-). set (v:=n mod span k (S b)).
    assert (C:shows k (S b) y v).
    { unfold shows in *. rewrite <-N. apply stable;[exact P|apply Nat.Div0.mod_mod]. }
    split;[|now apply reads_at]. exists v. split;[reflexivity|split].
    + apply Nat.mod_upper_bound;pose proof (span_pos k (S b));lia.
    + exact (initial k b y v Y C).
Qed.

Lemma pair k b n : n mod span k (S b)=n mod span k b \/
                    n mod span k (S b)=n mod span k b + span k b.
Proof.
  rewrite span_step. set (q:=span k b).
  replace (q+q) with (q*2) by lia. rewrite Nat.Div0.mod_mul_r.
  pose proof (Nat.mod_upper_bound (n/q) 2 ltac:(lia)).
  destruct (Nat.eq_dec (n/q mod 2) 0); [left|right];nia.
Qed.

Theorem coarse k b y (P:0<k) (Y:y mod cap b=0) :
   exact k (S b) b y (filter (parent k b y) (base k b)).
Proof.
  split;[apply NoDup_filter,base_distinct;assumption|]. intro x.
  rewrite filter_In. unfold parent. rewrite Bool.orb_true_iff,BinaryRows.period_nat.
  change (ShiftedRow.span_at k b) with (span k b).
  split.
  - intros [X C]. apply (base_at k b P) in X as (n&->&L&_).
    rewrite <- Nat2Z.inj_add,!reads_at in C. destruct C as [A|B].
    + exists n. now rewrite Nat.mod_small.
    + exists (n+span k b). split;[assumption|].
      replace (n+span k b) with (n+1*span k b) by lia.
      now rewrite Nat.Div0.mod_add,Nat.mod_small.
  - intros (n&N&<-). split.
    + apply (proj2 (before k b P)). exists n. split;[exact (initial _ _ _ _ Y N)|reflexivity].
    + rewrite <- Nat2Z.inj_add,!reads_at.
      unfold shows in *. rewrite <-N.
      destruct (pair k b n) as [E|E];[left|right];apply stable;try assumption;
        now rewrite <-E,Nat.Div0.mod_mod.
Qed.

(* Filter ordinary old starts by how their two extensions read. *)
Definition each k b y x :=
  (reads k (S b) y x && reads k (S b) y (x+BinaryRows.period k b)%Z)%bool.
Definition mixed k b x :=
  xorb (reads k (S b) 0 x) (reads k (S b) 0 (x+BinaryRows.period k b)%Z).
Definition locked k b y := length (filter (each k b y) (base k b)).
Definition splitCount k b := length (filter (mixed k b) (base k b)).
Definition size k b d y := length (possible k b d y).

Lemma census :
  let parents:=base 14 11 in
  let children:=BinaryRows.extend 14 11 parents in
  length parents=124 /\ length children=248 /\
  length (filter (parent 14 11 0) parents)=31 /\
  length (filter (reads 14 12 0) children)=60 /\
  length (filter (parent 14 11 2048) parents)=95 /\
  length (filter (reads 14 12 2048) children)=188 /\
  length (filter (each 14 11 0) parents)=29 /\
  length (filter (each 14 11 2048) parents)=93 /\
  length (filter (mixed 14 11) parents)=2.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem six_counts : size 14 11 11 0=124 /\ size 14 11 12 0=248 /\
    size 14 12 11 0=31 /\ size 14 12 12 0=60 /\
    size 14 12 11 2048=95 /\ size 14 12 12 2048=188.
Proof.
  assert (P:0<14) by lia.
  pose proof (counted _ _ _ _ _ P (before 14 11 P)) as A.
  pose proof (counted _ _ _ _ _ P (after 14 11 P)) as B.
  pose proof (counted _ _ _ _ _ P (coarse 14 11 0 P eq_refl)) as C.
  pose proof (counted _ _ _ _ _ P (refine_public 14 11 0 P eq_refl)) as D.
  pose proof (counted _ _ _ _ _ P (coarse 14 11 2048 P eq_refl)) as E.
  pose proof (counted _ _ _ _ _ P (refine_public 14 11 2048 P eq_refl)) as F.
  destruct census as (a&b&c&d&e&f&_).
  exact (conj (eq_trans A a) (conj (eq_trans B b) (conj (eq_trans C c)
    (conj (eq_trans D d) (conj (eq_trans E e) (eq_trans F f)))))).
Qed.

Theorem split_counts : splitCount 14 11=2 /\ locked 14 11 0=29 /\ locked 14 11 2048=93.
Proof.
  destruct census as (_&_&_&_&_&_&g&h&i).
  exact (conj i (conj g h)).
Qed.

Lemma charge k b d y c n (P:0<k) (L:0<d) (E:size k b d y=n) (N:0<n) :
    cost k b d y c <-> Nat.log2_up n<=c.
Proof.
  rewrite size_test by assumption. unfold size in E. rewrite E.
  apply Nat.log2_up_le_pow2;exact N.
Qed.

Theorem six_costs c :
    (cost 14 11 11 0 c <-> 7<=c) /\ (cost 14 11 12 0 c <-> 8<=c) /\
    (cost 14 12 11 0 c <-> 5<=c) /\ (cost 14 12 12 0 c <-> 6<=c) /\
    (cost 14 12 11 2048 c <-> 7<=c) /\ (cost 14 12 12 2048 c <-> 8<=c).
Proof.
  destruct six_counts as (a&b&d&e&f&g).
  assert (P:0<14) by lia. assert (X:0<11) by lia. assert (Y:0<12) by lia.
  exact (conj (charge 14 11 11 0 c 124 P X a ltac:(lia))
    (conj (charge 14 11 12 0 c 248 P Y b ltac:(lia))
    (conj (charge 14 12 11 0 c 31 P X d ltac:(lia))
    (conj (charge 14 12 12 0 c 60 P Y e ltac:(lia))
    (conj (charge 14 12 11 2048 c 95 P X f ltac:(lia))
          (charge 14 12 12 2048 c 188 P Y g ltac:(lia))))))).
Qed.
