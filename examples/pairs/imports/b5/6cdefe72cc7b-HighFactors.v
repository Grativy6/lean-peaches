(* Detect repeated divisibility on ordinary natural rows. The low
   values at 0 and 1 will replace the choice of a binary limit point. *)
From Stdlib Require Import Arith ZArith Lia.
Require Import PolynomialRows SplitRows NaturalOrder.
Require RowScale FlatRoster PairCut OddCarry OddArithmetic.
Open Scope Z_scope.

Lemma vl x : x<>0 -> (bits (depth x)|x).
Proof. intro H;destruct (extract _ H) as [m M]. exists (2*m+1);rewrite Z.mul_comm;exact M. Qed.
Lemma high_dvd x d : x<>0 -> (bits d|x) -> (d<=depth x)%nat.
Proof.
  intros N H. destruct (le_lt_dec d (depth x));auto.
  destruct (extract _ N) as [m M].
  apply (lower (S (depth x)) d x ltac:(lia)) in H.
  rewrite M in H at 2.
  rewrite twice,Z.mul_comm in H.
  apply Z.mul_divide_cancel_l in H;[|apply nonzero].
  destruct H as [r R];lia.
Qed.
Lemma depth_product x y : x<>0 -> y<>0 ->
   depth (x*y)=(depth x+depth y)%nat.
Proof.
  intros X Y. assert (A:x*y<>0) by nia.
  apply Nat.le_antisymm.
  - pose proof (vl _ A) as P.
    destruct (le_lt_dec (depth (x*y)) (depth x)) as [L|L];[lia|].
    pose proof (strip x y (depth (x*y)-depth x) (depth (x*y)) X ltac:(lia) P) as E.
    apply high_dvd in E;lia.
  - apply high_dvd;[exact A|]. rewrite concat.
    destruct (vl _ X) as [a A1]. destruct (vl _ Y) as [b B1].
    exists (a*b). rewrite A1 at 1. rewrite B1 at 1. ring.
Qed.
Lemma bits_mono a b : (a<=b)%nat -> bits a<=bits b.
Proof. intros. apply Z.divide_pos_le;[apply positive|now apply raise_bits]. Qed.
Lemma small_odd x w e r : w<>0 -> (x|w*bits e) ->
  bits r*Z.abs w < Z.abs x -> (bits r|x).
Proof.
  intros W D H. destruct (Z.eq_dec x 0) as [->|X];[apply Z.divide_0_r|].
  destruct (le_lt_dec r (depth x)) as [L|L].
  - exact (lower _ _ _ L (vl _ X)).
  - destruct (extract _ X) as [u U].
    assert (P:(2*u+1|bits e*w)).
    { rewrite (Z.mul_comm (bits e) w). eapply Z.divide_trans;[|exact D].
      exists (bits (depth x));exact U. }
    apply Z.gauss in P;[|rewrite Z.gcd_comm;apply OddCarry.cop;exists u;ring].
    apply Z.divide_abs_l in P. apply Z.divide_abs_r in P.
    pose proof (Z.divide_pos_le _ _ (proj2 (Z.abs_pos w) W) P) as B.
    pose proof (bits_mono (depth x) r ltac:(lia)).
    rewrite U,Z.abs_mul,(Z.abs_eq (bits (depth x))) in H by (pose proof (positive (depth x));lia).
    pose proof (positive (depth x)). nia.
Qed.
Lemma saturated n k : (n<=k)%nat -> RowScale.ways n k=OddArithmetic.power n.
Proof.
  intro L;induction L.
  - apply RowScale.all.
  - cbn [RowScale.ways]. rewrite FlatRoster.out by lia. lia.
Qed.
Lemma at_zero k : poly k 0=fact k.
Proof.
  change 0 with (Z.of_nat O) at 1.
  rewrite poly_eq,saturated by lia.
  change (fact k*1=fact k). ring.
Qed.
Lemma at_one k : (0<k)%nat -> poly k 1=fact k*2.
Proof.
  intro K. change 1 with (Z.of_nat (S O)) at 1.
  rewrite poly_eq,saturated by lia. reflexivity.
Qed.

Definition valued k (f:curve) :=
  forall r, exists n,(r<=n)%nat /\ RowScale.hit n k /\ (bits r | f (Z.of_nat n)).
Definition divides_count k (f:curve) :=
  exists a,a<>0 /\ forall x, (f x|a*poly k x).
Definition jump (f:curve) := Z.of_nat (depth (f 1))-Z.of_nat (depth (f 0)).

Lemma jump_poly k : (0<k)%nat -> jump (poly k)=1.
Proof.
  intro K. unfold jump. rewrite at_one,at_zero,depth_product
    by (pose proof (PairCut.fac_pos k);lia).
  change (Z.of_nat (depth (fact k)+1)-Z.of_nat (depth (fact k))=1). lia.
Qed.
Lemma base_nonzero k f : divides_count k f -> f 0<>0 /\ f 1<>0.
Proof.
  intros [a [A D]]. split;intro H.
  - specialize (D 0). rewrite H in D. apply Z.divide_0_l in D.
    pose proof (PairCut.positive_row k 0 ltac:(lia));nia.
  - specialize (D 1). rewrite H in D. apply Z.divide_0_l in D.
    pose proof (PairCut.positive_row k 1 ltac:(lia));nia.
Qed.
Lemma add_jump c f g h :
  c<>0 -> f 0<>0 -> f 1<>0 -> (forall x,c*f x=g x*h x) ->
  jump f=jump g+jump h.
Proof.
  intros C A B E. specialize (E 0) as U. specialize (E 1) as V.
  apply (f_equal depth) in U,V.
  assert (Q:g 0*h 0<>0) by (rewrite <-E;nia).
  assert (R:g 1*h 1<>0) by (rewrite <-E;nia).
  rewrite !depth_product in U,V by nia. unfold jump;lia.
Qed.

Lemma deep_factor k r f : (0<r)%nat -> degree r f -> divides_count k f ->
  forall d,exists m,forall n,(m<=n)%nat -> RowScale.hit n k ->
   (bits d | f (Z.of_nat n)).
Proof.
  intros R F [a [A H]] d. pose proof (PairCut.fac_pos k) as P.
  destruct (escapes _ _ R F (bits d*Z.abs (a*fact k))) as [x X].
  exists (Z.to_nat x);intros n N [_ [b E]].
  apply (small_odd _ (a*fact k) b d ltac:(nia));[|apply X;lia].
  specialize (H (Z.of_nat n)). rewrite poly_eq,E in H.
  unfold OddArithmetic.power in H. rewrite Nat2Z.inj_pow,Z.mul_assoc in H. exact H.
Qed.

Lemma divisors k f g h u : u<>0 -> divides_count k f ->
    (forall x,u*f x=g x*h x) -> divides_count k g /\ divides_count k h.
Proof.
  intros U [c [C H]] E. split;exists (u*c);split;try nia;intro x;
    destruct (H x) as [v V];rewrite <-Z.mul_assoc, V;
    replace (u*(v*f x)) with (v*(u*f x)) by ring;rewrite E.
  - exists (v*h x);ring.
  - exists (v*g x);ring.
Qed.

Lemma lower_remainder k d f g u q h :
   valued k g -> (0<d)%nat -> degree d f -> divides_count k f ->
   (forall x,u*f x=g x*q x+h x) -> valued k h.
Proof.
  intros G D F C A b. destruct (deep_factor _ _ _ D F C b) as [m M].
  destruct (G (Nat.max m b)) as [n [N [H P]]].
  exists n;split;[lia|]. split;[assumption|].
  replace (h (Z.of_nat n)) with
     (u*f (Z.of_nat n)-g (Z.of_nat n)*q (Z.of_nat n)) by (rewrite A;ring).
  apply Z.divide_sub_r;[apply Z.divide_mul_r,M;auto;lia|].
  apply Z.divide_mul_l. exact (lower b (Nat.max m b) _ ltac:(lia) P).
Qed.
