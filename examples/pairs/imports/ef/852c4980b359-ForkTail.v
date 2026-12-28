(* Charge all later degrees to the interpolation indices in the reading. *)
From Stdlib Require Import Arith Lia ZArith.
Require Import PolynomialRows SplitRows ThreeCorners Segment WordScale
   ScaledRows MixedTail ForkModel Minima.
Open Scope Z_scope.

Lemma near_base a d n : above (fee a d n) (base a d n).
Proof.
  induction n;[intro;apply Z.divide_1_l|].
  cbn [base fee]. apply product_low;exact IHn.
Qed.
Definition samples k a d := Z.to_nat ((Z.of_nat k+bits d-a)/bits d).
Lemma empty n a d : 0<=a<bits d -> Z.of_nat n<a -> samples n a d=O.
Proof.
  intros T E. unfold samples. rewrite Z.div_small by lia;easy.
Qed.
Lemma quotient x b : 0<b -> 0<=x ->
  Z.to_nat ((x+1)/b)=(Z.to_nat (x/b)+
    if ((-(x+1)) mod b =? 0)%Z then 1 else 0)%nat.
Proof.
  intros B X. pose proof (Z.div_mod x b ltac:(lia)) as E.
  pose proof (Z.mod_pos_bound x b B) as R.
  pose proof (Z.div_pos x b X) as Q.
  destruct (Z.eq_dec (x mod b+1) b).
  - assert (V:x+1=b*(x/b+1)) by nia.
    assert (T: (-(x+1)) mod b=0).
    { apply Z.mod_divide;[lia|]. exists (-(x/b+1));nia. }
    rewrite T,Z.eqb_refl,V,Z.mul_comm,Z.div_mul by lia. lia.
  - assert (V:x/b=(x+1)/b) by (apply (Z.div_unique _ _ _ (x mod b+1));lia).
    assert (T: (-(x+1)) mod b<>0).
    { intro bad. apply Z.mod_opp_l_z in bad;[|lia]. rewrite Z.opp_involutive in bad.
      apply Z.div_exact in bad;[|lia]. rewrite <-V in bad. lia. }
    apply Z.eqb_neq in T. rewrite T,<-V. lia.
Qed.
Lemma more k a d : 0<=a<bits d ->
  samples (S k) a d=(samples k a d+carries (a-Z.of_nat (S k)) d)%nat.
Proof.
  intro A. unfold samples,carries. rewrite Nat2Z.inj_succ.
  replace (Z.succ (Z.of_nat k)+bits d-a) with (Z.of_nat k+bits d-a+1) by lia.
  rewrite quotient by lia.
  replace (-(Z.of_nat k+bits d-a+1)) with (a-Z.succ (Z.of_nat k)+(-1)*bits d) by ring.
  rewrite Z.mod_add by lia. easy.
Qed.

Definition ready k a d n m :=
   exists v, (v+d <= fee a d (S n)+n)%nat /\
     tier v (samples n a d+m) (piece (Z.of_nat k) a d n).
Lemma next k a d n m : 0<=a<bits d -> ready k a d n m -> ready k a d (S n) m.
Proof.
  intros A [v [T F]].
  set (x:=a-Z.of_nat (S n)). set (h:=height x d).
  exists (h+v)%nat. split.
  - change (h+v+d <= (h+fee a d (S n))+S n)%nat. lia.
  - rewrite more by easy. replace (samples n a d+carries (a-Z.of_nat (S n)) d+m)%nat
      with (samples n a d+m+carries x d)%nat by (unfold x;lia).
    apply (transport _ _ _ _ (product x d _ _ _ F)).
    intro j. change (bits (S (h+v)) |
        line x d (piece (Z.of_nat k) a d n) j+W (Z.of_nat k) (S n)*base a d (S n) j-
        line x d (piece (Z.of_nat k) a d n) j).
    rewrite Z.add_comm,Z.add_simpl_r,W_ok.
    pose proof (low_height x d).
    apply (lower _ (S n+fee a d (S n))%nat);[unfold h;lia|].
    rewrite concat. apply times_dvd;[unfold weight;apply Z.divide_mul_l,Z.divide_factor_r|apply near_base].
Qed.
Theorem propagate k a d n v m :
  0<=a<bits d -> Z.of_nat n<a -> (n<=k)%nat ->
  (v+d <= fee a d (S n)+n)%nat ->
  tier v m (piece (Z.of_nat k) a d n) ->
  degree (full k a d) (samples k a d + m).
Proof.
  intros A N K T F.
  assert (R:forall j, (n<=j)%nat -> ready k a d j m).
  { intros j L. induction L;[exists v;rewrite (empty _ _ _ A N),Nat.add_0_l;auto|].
    apply next;auto. }
  destruct (R k K) as [u [_ U]]. exists u. exact U.
Qed.
