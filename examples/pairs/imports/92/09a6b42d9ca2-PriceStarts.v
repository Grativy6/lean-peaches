(* The two observed residue periods are counted directly. For any
   proposed pair of Boolean streams this proves the price forced by
   the allowance on the larger stream and the mandatory omissions. *)
From Stdlib Require Import Arith ZArith Lia.
Open Scope Z_scope.

Definition D := 18889465931478580854784.
Definition P := 9671406556917033397649408.
Definition capacity := 1574122160956548404568.
Definition residue := 7699581298329487665199.
Definition first := 1624494070107157953509377.
Definition old := 1650509502228355999000049.
Definition charge n x := exists c:Z,
   P*c<=capacity*n+74*P /\ x+n/D<=c+(n+(8*D-1))/(8*D).

Definition hit (w z:Z) := ((z-residue) mod w =?0).
Definition unit (b:bool) := if b then 1 else 0.
Fixpoint count (a:Z) (n:nat) (f:Z->bool) : Z :=
  match n with O=>0 | S t=>count a t f+unit (f (a+Z.of_nat t)) end.

Definition admitted (pool actual:Z->bool) := forall z,
  (actual z=true -> pool z=true) /\
  (hit D z=true -> hit (8*D) z=false -> pool z=true /\ actual z=false).

Definition report (a n x:nat) := exists pool actual:Z->bool,
   admitted pool actual /\
   P*count (Z.of_nat a) n pool<=capacity*Z.of_nat n+74*P /\
   count (Z.of_nat a) n actual=Z.of_nat x.

Lemma clock w z : 0<w ->
  w*unit (hit w z) = 1+(z-residue-1) mod w-(z-residue) mod w.
Proof.
  intro W. set (v:=z-residue). unfold hit. fold v.
  pose proof (Z.div_mod v w ltac:(lia)).
  pose proof (Z.mod_pos_bound v w W).
  destruct (v mod w =? 0) eqn:E.
  - apply Z.eqb_eq in E.
    replace ((v-1) mod w) with (w-1) by (apply (Z.mod_unique _ _ (v/w-1));[lia|nia]).
    cbn [unit]. lia.
  - apply Z.eqb_neq in E.
    replace ((v-1) mod w) with (v mod w-1) by (apply (Z.mod_unique _ _ (v/w));lia).
    cbn [unit]. lia.
Qed.

Lemma run a n w : 0<w -> w*count a n (hit w)=
    Z.of_nat n + (a-residue-1) mod w - (a+Z.of_nat n-residue-1) mod w.
Proof.
  intro W. induction n.
  - cbn [count]. rewrite Z.mul_0_r. replace (a+Z.of_nat 0%nat) with a by lia;lia.
  - cbn [count]. rewrite Z.mul_add_distr_l,IHn,clock by lia.
    rewrite Nat2Z.inj_succ. replace (a+Z.succ (Z.of_nat n)-residue-1)
     with (a+Z.of_nat n-residue) by lia. lia.
Qed.

Lemma blocks a n w : 0<w -> Z.of_nat n/w <= count a n (hit w) <=
   (Z.of_nat n+(w-1))/w.
Proof.
  intro W. pose proof (run a n w W).
  pose proof (Z.mod_pos_bound (a-residue-1) w W).
  pose proof (Z.mod_pos_bound (a+Z.of_nat n-residue-1) w W).
  pose proof (Z.div_mod (Z.of_nat n) w ltac:(lia)).
  pose proof (Z.mod_pos_bound (Z.of_nat n) w W).
  split.
  - destruct (Z_le_gt_dec (Z.of_nat n/w) (count a n (hit w)));[lia|].
    assert (I:count a n (hit w)+1<=Z.of_nat n/w) by lia.
    pose proof (Z.mul_le_mono_nonneg_l _ _ _ (Z.lt_le_incl _ _ W) I) as gap.
    rewrite Z.mul_add_distr_l in gap. lia.
  - apply Z.div_le_lower_bound;lia.
Qed.

Lemma retained a n pool actual : admitted pool actual ->
 count a n actual+count a n (hit D)<=count a n pool+count a n (hit (8*D)).
Proof.
  intro A. induction n;[cbn [count];lia|].
  specialize (A (a+Z.of_nat n)). cbn [count].
  destruct (actual (a+Z.of_nat n)),(pool (a+Z.of_nat n)),
    (hit D (a+Z.of_nat n)),(hit (8*D) (a+Z.of_nat n));cbn [unit];intuition (lia || discriminate).
Qed.

Theorem handoff a n x : report a n x -> charge (Z.of_nat n) (Z.of_nat x).
Proof.
  intros [pool [actual [A [B E]]]]. exists (count (Z.of_nat a) n pool).
  split;[easy|].
  pose proof (retained (Z.of_nat a) n _ _ A).
  pose proof (blocks (Z.of_nat a) n D ltac:(unfold D;lia)).
  pose proof (blocks (Z.of_nat a) n (8*D) ltac:(unfold D;lia)).
  lia.
Qed.

Theorem strict n x : first<=n -> charge n x -> 6144*x<n.
Proof.
  intros T [c [C H]].
  pose proof (Z.div_mod n D ltac:(unfold D;lia)).
  pose proof (Z.mod_pos_bound n D ltac:(unfold D;lia)).
  pose proof (Z.div_mod (n+(8*D-1)) (8*D) ltac:(unfold D;lia)).
  pose proof (Z.mod_pos_bound (n+(8*D-1)) (8*D) ltac:(unfold D;lia)).
  unfold first in T. unfold P,capacity in C.
  destruct (Z_le_gt_dec (87*D) n) as [L|L].
  - assert (A:87<=n/D) by (apply Z.div_le_lower_bound;unfold D in *;lia).
    unfold D in *. lia.
  - destruct (Z_le_gt_dec (86*D) n) as [M|M].
    + assert (A:86<=n/D) by (apply Z.div_le_lower_bound;unfold D in *;lia).
      assert (B:(n+(8*D-1))/(8*D)<12) by (apply Z.div_lt_upper_bound;unfold D in *;lia).
      unfold D in *. lia.
    + assert (A:85<=n/D) by (apply Z.div_le_lower_bound;unfold D in *;lia).
      assert (B:(n+(8*D-1))/(8*D)<12) by (apply Z.div_lt_upper_bound;unfold D in *;lia).
      unfold D in *. lia.
Qed.

Definition last := 1624494070107157953509376.
Definition witness := 264403331723170239829.
Lemma boundary : charge last witness /\ 6144*witness=last /\ last+1=first.
Proof.
  split;[exists (witness+74);split|split];vm_compute;reflexivity || easy.
Qed.
