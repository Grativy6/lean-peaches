(* On the moving column, adding z strides changes digit j by z modulo 2.
   Odd arithmetic determines z modulo an odd number, leaving both parities. *)
From Stdlib Require Import Arith Lia ZArith.
Require Import PolynomialRows SplitRows OddCarry.
Require PublicCounter ShiftedRow RowScale.
Open Scope Z_scope.

Definition count k n := Z.of_nat (RowScale.ways (Z.to_nat n) k).
Definition stride k j := bits (Nat.log2 k+j).

Lemma pow_nat i : Z.of_nat (PublicCounter.pow i) = bits i.
Proof. unfold PublicCounter.pow,bits;rewrite Nat2Z.inj_pow;reflexivity. Qed.
Lemma nat_div a b : (Z.of_nat a|Z.of_nat b) -> Nat.divide a b.
Proof.
  intro E. destruct (Nat.eq_dec a 0) as [->|N].
  - apply Z.divide_0_l in E. replace b with 0%nat by lia;apply Nat.divide_refl.
  - destruct E as [u U]. exists (Z.to_nat u).
    assert (0<=u) by nia. apply Nat2Z.inj. rewrite Nat2Z.inj_mul,Z2Nat.id by lia. exact U.
Qed.

Lemma single k n j : (0<k)%nat -> 0<=n -> (bits (Nat.log2 k)|n) ->
  exists a, count k (n+stride k j)-count k n=(2*a+1)*bits j.
Proof.
  intros K H D.
  assert (J:Nat.divide (PublicCounter.pow (Nat.log2 k)) (Z.to_nat n)).
  { apply nat_div. rewrite pow_nat,Z2Nat.id by lia;exact D. }
  destruct (ShiftedRow.moving _ _ j _ (ShiftedRow.top k K) J) as [a A].
  unfold PublicCounter.unit in A.
  rewrite !ShiftedRow.read_row,pow_nat in A.
  exists a. unfold count,stride. rewrite <- (pow_nat (Nat.log2 k+j)).
  rewrite Z2Nat.inj_add,Nat2Z.id by lia. exact A.
Qed.

Lemma strides k n j z : (0<k)%nat -> 0<=n -> (bits (Nat.log2 k)|n) -> 0<=z ->
  exists a,count k (n+stride k j*z)-count k n=(2*a+z)*bits j.
Proof.
  intros K H D Z0. replace z with (Z.of_nat (Z.to_nat z)) by (rewrite Z2Nat.id by lia;reflexivity).
  generalize (Z.to_nat z);clear z Z0. intro r;induction r.
  - exists 0. rewrite Nat2Z.inj_0,Z.mul_0_r,Z.add_0_r. ring.
  - destruct IHr as [v V].
    assert (M:(bits (Nat.log2 k)|n+stride k j*Z.of_nat r)).
    { apply Z.divide_add_r;[assumption|apply Z.divide_mul_l,raise_bits;lia]. }
    assert (P:0<stride k j) by apply positive.
    destruct (single k (n+stride k j*Z.of_nat r) j K ltac:(nia) M) as [a A].
    exists (a+v). rewrite Nat2Z.inj_succ.
    replace (n+stride k j*Z.succ (Z.of_nat r)) with
        (n+stride k j*Z.of_nat r+stride k j) by ring.
    nia.
Qed.

Definition parity k n j y c := (count k n-y)/bits j+c.
Definition select k n j y c p := if parity k n j y c mod 2 =? 0 then c else c+p.

Lemma digit k n j y u c : (0<k)%nat -> 0<=n -> (bits (Nat.log2 k)|n) ->
  (bits j|count k n-y) -> Z.Odd u -> 0<=u*c ->
  ((bits (S j)|count k (n+stride k j*(u*c))-y) <-> (2|parity k n j y c)).
Proof.
  intros K H D [v V] U C.
  destruct (strides k n j (u*c) K H D C) as [a A].
  unfold parity. rewrite V,Z.div_mul by apply nonzero.
  destruct U as [z Z0]. rewrite twice.
  replace (count k (n+stride k j*(u*c))-y)
    with ((v+c+2*(a+z*c))*bits j) by (rewrite Z0 in *;nia).
  rewrite Z.mul_divide_cancel_r by apply nonzero.
  split;intros [w W];[exists (w-a-z*c)|exists (w+a+z*c)];nia.
Qed.

Lemma choose k n j y u c p : (0<k)%nat -> 0<=n -> (bits (Nat.log2 k)|n) ->
   (bits j|count k n-y) -> Z.Odd u -> 0<u -> Z.Odd p -> 0<p -> 0<c ->
   (bits (S j)|count k (n+stride k j*(u*select k n j y c p))-y).
Proof.
  intros K H D Y U V P Q C. unfold select.
  destruct (Z.eqb_spec (parity k n j y c mod 2) 0) as [A|A].
  - apply (proj2 (digit k n j y u c K H D Y U ltac:(nia))).
    apply Z.mod_divide;lia.
  - apply (proj2 (digit k n j y u (c+p) K H D Y U ltac:(nia))).
    destruct P as [r R].
    pose proof (Z.mod_pos_bound (parity k n j y c) 2 ltac:(lia)).
    pose proof (Z.div_mod (parity k n j y c) 2 ltac:(lia)).
    exists (parity k n j y c/2+r+1). unfold parity in *. lia.
Qed.
