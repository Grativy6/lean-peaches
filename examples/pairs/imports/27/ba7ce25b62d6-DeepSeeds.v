From Stdlib Require Import ZArith Arith Lia.
Require Import OddArithmetic PolynomialRows SplitRows.
Open Scope Z_scope.

Lemma cast n : Z.of_nat (power n)=bits n.
Proof. unfold power. rewrite Nat2Z.inj_pow. reflexivity. Qed.

Definition seed (f:Z->Z) (x r q:nat) :=
   (q+2<=r+r)%nat /\ (bits q | f (Z.of_nat x)) /\
   (bits (S q) | f (Z.of_nat x+bits r) - f (Z.of_nat x) - bits q).

Lemma tangent d x r q a b c f : grade (S (S d)) a b c f -> (q+2<=r+r)%nat ->
   forall j:Z, exists u:Z, f (x+bits r*j)=f x+j*(f (x+bits r)-f x)+bits (q+2)*u.
Proof.
  intros [_ [_ P]] H j. destruct (P x) as [g [[_ [_ G]] A]].
  destruct (G (x+bits r)) as [h [_ B]].
  destruct (raise_bits _ _ H) as [t T]. rewrite concat in T.
  exists (t*j*(j-1)*h (x+bits r*j)).
  replace (bits (q+2)*(t*j*(j-1)*h (x+bits r*j))) with
     (t*bits (q+2)*(j*(j-1)*h (x+bits r*j))) by ring. rewrite <-T.
  replace (bits r*bits r*(j*(j-1)*h (x+bits r*j))) with
    ((x+bits r*j-x)*((x+bits r*j-(x+bits r))*h (x+bits r*j))) by ring.
  rewrite <-B,(Z.mul_sub_distr_l (x+bits r*j-x)),<-A.
  replace ((x+bits r*j-x)*g (x+bits r)) with (j*((x+bits r-x)*g (x+bits r))) by ring.
  rewrite <-A. ring.
Qed.

Lemma advance d x r q a b c f : grade (S (S d)) a b c f -> seed f x r q ->
   exists y, (x<y)%nat /\ (bits r | Z.of_nat y-Z.of_nat x) /\ seed f y (S r) (S q).
Proof.
  intros P [R [[z C] [v V]]].
  assert (E:exists (j:nat) (i:Z), (0<j)%nat /\ z+Z.of_nat j=2*i).
  { pose proof (Z.div_mod z 2 ltac:(lia)). pose proof (Z.mod_pos_bound z 2 ltac:(lia)). destruct (Z.eq_dec (z mod 2) 0).
    - exists 2%nat,(z/2+1);lia.
    - exists 1%nat,(z/2+1);lia. }
  destruct E as [j [i [J I]]].
  exists (x+power r*j)%nat. split;[pose proof (p_pos r);nia|].
  unfold seed. rewrite Nat2Z.inj_add,Nat2Z.inj_mul,cast. split;[exists (Z.of_nat j);ring|].
  split;[lia|].
  destruct (tangent d (Z.of_nat x) r q _ _ _ _ P R (Z.of_nat j)) as [u U].
  destruct (tangent d (Z.of_nat x) r q _ _ _ _ P R (Z.of_nat j+2)) as [w W].
  replace (q+2)%nat with (S (S q)) in U,W by lia.
  rewrite !SplitRows.twice in U. rewrite !SplitRows.twice in W.
  rewrite SplitRows.twice in V. rewrite !SplitRows.twice.
  split.
  - exists (i+Z.of_nat j*v+2*u). rewrite U. replace (f (Z.of_nat x+bits r)-f (Z.of_nat x)) with (bits q+v*(2*bits q)) by lia. rewrite C.
    replace z with (2*i-Z.of_nat j) by lia. ring.
  - exists (v+w-u). replace (Z.of_nat x+bits r*Z.of_nat j+2*bits r)
      with (Z.of_nat x+bits r*(Z.of_nat j+2)) by ring.
    rewrite W,U. replace (f (Z.of_nat x+bits r)-f (Z.of_nat x)) with
      (bits q+v*(2*bits q)) by lia. ring.
Qed.

Theorem climb d x r q a b c f : grade (S (S d)) a b c f -> seed f x r q ->
   forall i, exists y, (x+i<=y)%nat /\ (bits r | Z.of_nat y-Z.of_nat x) /\
                         seed f y (r+i) (q+i).
Proof.
  intros P H i. induction i.
  - exists x. rewrite !Nat.add_0_r,Z.sub_diag. split;[lia|]. split;[apply Z.divide_0_r|auto].
  - destruct IHi as [y [L [E T]]].
    destruct (advance _ _ _ _ _ _ _ _ P T) as [z [Y [F S0]]].
    exists z. split;[lia|]. rewrite !Nat.add_succ_r. split;[|exact S0].
    replace (Z.of_nat z-Z.of_nat x) with (Z.of_nat z-Z.of_nat y+(Z.of_nat y-Z.of_nat x)) by ring.
    apply Z.divide_add_r;[apply (lower _ _ _ (Nat.le_add_r _ _) F)|assumption].
Qed.
