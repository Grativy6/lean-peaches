(* Apply the two independent costs to the same nonzero integer. *)
From Stdlib Require Import Arith Lia ZArith.
Require Import NoFreePair TwoPrices FirstSlope NaturalOrder PolynomialRows SplitRows
   HighFactors SlotHeight SmallPair HitPrices ChargedSlot OddCarry TapeShift.
Require RowScale PairCut.
Open Scope nat_scope.

Definition makers k H := forall t,0<t -> exists p q,
   bounded (span k*t) (H*t) p /\ bounded (span k*t) (H*t) q /\
   nontrivial p q /\ diagonal k (32*t) p q.

Lemma retained x y a m r t :
   (bits a|x-y)%Z -> 29*t<=m-r ->
   (bits (29*t*a)|(x-y)^Z.of_nat (m-r))%Z.
Proof.
  intros H L. eapply Z.divide_trans;[|exact (lift_power _ _ (m-r) H)].
  rewrite block_power. apply raise_bits;nia.
Qed.

Lemma incompatible k b x y u v t a C H :
   3<=k -> endless k -> regular k b -> makers k H ->
   RowScale.hit x k -> RowScale.hit y k -> 2*k<=y ->
   Nat.log2 x=u -> Nat.log2 y=v ->
   lowerLimit k C H<=u -> baseCost k<=C -> a+C=k*u ->
   (bits a|Z.of_nat x-Z.of_nat y)%Z ->
   0<t -> k+1<=t -> 32*t*u<=v -> S v<=33*t*u ->
   False.
Proof.
  intros K E R B X Y Y0 U V L C0 A M T T1 F F1.
  destruct (B t T) as [p [q [[D P] [[D' Q] [N G]]]]].
  assert (I:0<x) by (destruct X;lia).
  assert (J:0<y) by lia.
  pose proof (PairCut.positive_row k (Z.of_nat x) ltac:(lia)) as PX.
  set (m:=32*t-1). assert (next:S m=32*t) by (unfold m;lia).
  rewrite <-next in G.
  destruct (degree_gap _ _ _ K T next) as [D1 D2].
  destruct (survives k b (span k*t) m (2*t+k+1) p q (Z.of_nat x) (Z.of_nat y)
     ltac:(lia) E R ltac:(lia) D1 D2 D D' N G) as [r [D3 NZ]].
  assert (B0:29*t*a+baseCost k<=k*v)
    by (exact (large_hit u v a k t C A C0 T F)).
  assert (Z0:(bits (29*t*a)|pairKey p q (Z.of_nat y) r (Z.of_nat x))%Z).
  { apply (send p q _ _ (Z.of_nat y) (S m) r _ (poly k (Z.of_nat y))).
    - apply G.
    - apply (paid k y);[lia|exact Y0|exact Y|now rewrite V].
    - apply (retained _ _ a _ _ _ M);lia. }
  pose proof (lower_value _ _ NZ Z0) as lo.
  pose proof (magnitude _ I) as W. pose proof (magnitude _ J) as W'.
  rewrite U in W;rewrite V in W'.
  pose proof (read_bound _ _ (span k*t) (H*t) (Z.of_nat x) (Z.of_nat y)
     u v r D D' P Q ltac:(lia) ltac:(lia)) as hi.
  pose proof (bits_order _ _ (Z.le_trans _ _ _ lo hi)) as L0.
  exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ (strict _ _ _ _ _ _ _ K T F1 L A) L0)).
Qed.

From Stdlib Require Import Classical_Prop.
Definition persistent k (m i:nat) :=
   forall r,exists n, r<=n /\ RowScale.hit n k /\ n mod m=i.

Lemma lane k m : 0<m -> endless k -> exists i,persistent k m i.
Proof.
  intros M E. apply NNPP;intro N.
  assert (B:forall l,exists U,forall n,U<=n -> RowScale.hit n k -> l<=n mod m).
  { induction l.
    - exists 0;intros;lia.
    - destruct IHl as [U H].
      assert (F:exists V,forall n,V<=n -> RowScale.hit n k -> n mod m<>l).
      { apply NNPP. intro D. apply N;exists l;intro a. apply NNPP;intro C.
        apply D;exists a;intros n G A T. apply C;now exists n. }
      destruct F as [V J]. exists (U+V);intros n L P.
      specialize (H n ltac:(lia) P);specialize (J n ltac:(lia) P);lia. }
  destruct (B m) as [U H]. destruct (E U) as [n [P Q]].
  specialize (H n P Q);pose proof (Nat.mod_upper_bound n m ltac:(lia));lia.
Qed.

Theorem stop_large k : 3<=k -> ~endless k.
Proof.
  intros K E. destruct (point k ltac:(lia)) as [t [q [T [D R]]]].
  destruct (auxiliary k) as [H B].
  set (C:=q+baseCost k).
  destruct (lane k (2^q) ltac:(pose proof (Nat.pow_nonzero 2 q ltac:(lia));lia) E) as [i I].
  destruct (I (2*k+q+2^lowerLimit k C H)) as [x [X [HX E1]]].
  set (u:=Nat.log2 x).
  assert (U:lowerLimit k C H<=u).
  { unfold u. replace (lowerLimit k C H) with
        (Nat.log2 (2^lowerLimit k C H)) at 1 by (rewrite Nat.log2_pow2;lia).
    apply Nat.log2_le_mono;lia. }
  set (L:=(32+k+1)*(32*u)).
  destruct (I (x+2^L)) as [y [Y [HY E2]]].
  set (v:=Nat.log2 y).
  assert (V:L<=v).
  { unfold v. replace L with (Nat.log2 (2^L)) at 1 by (rewrite Nat.log2_pow2;lia).
    apply Nat.log2_le_mono;lia. }
  assert (W:u<=v) by (apply Nat.log2_le_mono;lia).
  assert (F:(bits q|Z.of_nat y-Z.of_nat x)%Z).
  { rewrite <-E1 in E2. apply (f_equal Z.of_nat) in E2.
    rewrite !Nat2Z.inj_mod,Nat2Z.inj_pow in E2.
    exact (mod_diff _ _ _ (nonzero q) E2). }
  set (a:=k*u-C). unfold lowerLimit in U.
  assert (A:a+C=k*u) by (unfold a;nia).
  assert (M:(bits a|Z.of_nat y-Z.of_nat x)%Z).
  { apply (long_step _ _ q _ _ a T (D x ltac:(lia) HX) F).
    - apply paid;[lia|lia|exact HX|]. fold u. unfold C in A;lia.
    - apply paid;[lia|lia|exact HY|]. fold v. unfold C in A;nia. }
  destruct (choose_scale k u v ltac:(lia) V) as [j [J [J0 [J1 J2]]]].
  apply (incompatible k q x y u v j a C H K E R B HX HY ltac:(lia) eq_refl eq_refl
     U ltac:(unfold C;lia) A).
  - replace (Z.of_nat x-Z.of_nat y)%Z with (-(Z.of_nat y-Z.of_nat x))%Z by ring.
    now apply Z.divide_opp_r.
  - lia.
  - exact J0.
  - exact J1.
  - exact J2.
Qed.
