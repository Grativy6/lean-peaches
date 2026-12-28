(* Exact implications for integer sizes. The witnesses at 240 and 143
   are examples for the two scalar tests only. *)
From Stdlib Require Import ZArith Arith Lia.
Open Scope Z_scope.

Definition bits n := Z.log2 n+1.
Definition radius n := Z.sqrt n+1.
Definition first k n := 33*k<512*radius n.
Definition second k n := 100*(bits n*k)<=1275*k+1168*(bits n*radius n).
Definition broad := 58905625000000.
Definition uniform (test:Z->Z->Prop) c :=
  forall k n, 0<=k -> 2^511<=n -> test k n -> k^2<c*n.

Lemma lot n (long:2^511<=n) :
    2048<=Z.sqrt n /\ 512<=bits n /\ Z.sqrt n*Z.sqrt n<=n /\
    n<=radius n*radius n /\ radius n*radius n<=4*n.
Proof.
  assert (many:2048<=Z.sqrt n) by
     (apply (proj1 (Z.sqrt_le_square n 2048 ltac:(lia) ltac:(lia)));lia).
  assert (len:511<=Z.log2 n) by (apply Z.log2_le_pow2;lia).
  pose proof (Z.sqrt_spec n ltac:(lia)) as pair. cbn zeta in pair.
  unfold bits,radius. unfold Z.succ in pair;nia.
Qed.

Lemma first_limit k n (pos:0<=k) (long:2^511<=n) (paid:first k n) :
    k^2<241*n.
Proof.
  pose proof (lot _ long). unfold first,radius in paid.
  assert (a:33^2*k^2<512^2*(Z.sqrt n+1)^2) by nia.
  assert (b:512^2*(Z.sqrt n+1)^2<33^2*241*Z.sqrt n^2) by nia.
  nia.
Qed.

Lemma second_limit k n (pos:0<=k) (long:2^511<=n) (paid:second k n) :
    k^2<144*n.
Proof.
  destruct (lot _ long) as [hi [len [le _]]].
  assert (take:49925*k<=598016*radius n).
  { apply (proj2 (Z.mul_le_mono_pos_l _ _ (bits n) ltac:(lia))).
    unfold second in paid. nia. }
  unfold radius in take. assert (k<12*Z.sqrt n) by lia. nia.
Qed.

Lemma paid_at (test:Z->Z->Prop) n k c d :
    uniform test c -> 0<=k -> 2^511<=n -> test k n -> d*n<=k^2 -> d+1<=c.
Proof.
  intros rule pos large trial low. specialize (rule _ _ pos large trial). nia.
Qed.

Theorem first_sharp c : uniform first c <-> 241<=c.
Proof.
  split.
  - intro bound. set (r:=2^256). set (k:=512*r/33).
    assert (check:0<=k /\ 2^511<=r*r /\ first k (r*r) /\ 240*(r*r)<=k^2).
    { vm_compute;repeat split;try discriminate;reflexivity. }
    destruct check as [pos [lo [ok lower]]].
    exact (paid_at _ _ _ c 240 bound pos lo ok lower).
  - intros hi k n pos long paid. pose proof (first_limit _ _ pos long paid);nia.
Qed.

Theorem second_sharp c : uniform second c <-> 144<=c.
Proof.
  split.
  - intro bound. set (r:=3*2^254). set (k:=299*r/25).
    assert (check:0<=k /\ 2^511<=r*r /\ second k (r*r) /\ 143*(r*r)<=k^2).
    { vm_compute;repeat split;try discriminate;reflexivity. }
    destruct check as [pos [lo [ok lower]]].
    exact (paid_at _ _ _ c 143 bound pos lo ok lower).
  - intros hi k n pos long paid. pose proof (second_limit _ _ pos long paid);nia.
Qed.

Lemma sum_price x y a b n (ax:x^2<=a^2*n) (by0:y^2<=b^2*n)
    (pos:0<a) (good:0<b) : (x+y)^2<=(a+b)^2*n.
Proof.
  apply (proj2 (Z.mul_le_mono_pos_l _ _ (a*b) ltac:(nia))).
  pose proof (Z.mul_le_mono_nonneg_l _ _ (b*(a+b)) ltac:(nia) ax).
  pose proof (Z.mul_le_mono_nonneg_l _ _ (a*(a+b)) ltac:(nia) by0).
  pose proof (Z.square_nonneg (b*x-a*y)).
  nia.
Qed.

Lemma short_limit k n u (pos:0<=k) (more:16<=n) (small:n<2^511)
    (nonneg:0<=u) (cap:u^4<=1595^4*n)
    (fee:k<=3*u^2+42*(bits n*radius n)) :
    k^2<broad*n.
Proof.
  assert (len:0<=bits n<=511).
  { unfold bits. pose proof (Z.log2_nonneg n).
    pose proof (proj1 (Z.log2_lt_pow2 n 511 ltac:(lia)) small). lia. }
  pose proof (Z.sqrt_spec n ltac:(lia)) as root. cbn zeta in root.
  pose proof (Z.sqrt_nonneg n).
  assert (a:(3*u^2)^2<=7632075^2*n) by nia.
  assert (b:(42*(bits n*radius n))^2<=42924^2*n).
  { assert (r:radius n^2<=4*n) by (unfold radius;nia).
    assert (low:(bits n)^2<=511^2) by nia.
    pose proof (Z.mul_le_mono_nonneg (bits n^2) (511^2) (radius n^2) (4*n) ltac:(nia) low ltac:(nia) r).
    nia. }
  pose proof (sum_price _ _ _ _ _ a b ltac:(lia) ltac:(lia)).
  unfold broad. nia.
Qed.
