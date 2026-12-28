From Stdlib Require Import Arith Lia List.

(* Take steps of length q = floor(n/h) around the ring.  Divide the
   residues into consecutive blocks of width q, possibly ending in a
   shorter block.  The label is the index of the block we land in. *)
Theorem labels (n h u : nat) (hh : 1 <= h <= n) (hu : n <= u * (n / h)) :
  exists code : nat -> nat,
    (forall i, i < n -> code i < u) /\
    (forall i j, i < j -> j < n -> code i = code j ->
       h <= j-i /\ h <= n+i-j).
Proof.
  set (q := n / h) in *.
  assert (hn : n <> 0) by lia.
  assert (hq : q <> 0).
  { intro H. rewrite H, Nat.mul_0_r in hu. lia. }
  assert (fit : h * q <= n).
  { unfold q. pose proof (Nat.div_mod n h ltac:(lia)). lia. }
  set (code := fun i => ((i * q) mod n) / q).
  exists code. split.
  - intros i _. unfold code.
    apply Nat.Div0.div_lt_upper_bound. rewrite (Nat.mul_comm q u).
    pose proof (Nat.mod_upper_bound (i * q) n hn). lia.
  - (* Before reduction modulo n, the block containing i*q starts
       at its lap number times n plus its label times q. *)
    set (lap := fun i => (i * q) / n).
    assert (block : forall i,
      n * lap i + q * code i <= i * q < n * lap i + q * code i + q).
    { intro i. unfold lap, code.
      pose proof (Nat.div_mod (i * q) n hn).
      pose proof (Nat.div_mod ((i * q) mod n) q hq).
      pose proof (Nat.mod_upper_bound ((i * q) mod n) q hq).
      lia. }
    assert (apart : forall x y, x < y -> code x = code y -> h <= y - x).
    { intros x y hxy same.
      pose proof (block x) as bx. rewrite same in bx.
      pose proof (block y) as by'.
      (* A full step leaves the block, so a repeated label must
         occur on a later lap. *)
      assert (cross : lap x < lap y).
      { apply Nat.nle_gt. intro back.
        pose proof (Nat.mul_le_mono_l _ _ n back).
        pose proof (Nat.mul_le_mono_r _ _ q hxy).
        nia. }
      (* The distance between visits is strictly greater than n-q.
         Even h-1 steps would cover at most n-q. *)
      apply Nat.nlt_ge. intro short.
      assert (bound : S y <= x + h) by lia.
      pose proof (Nat.mul_le_mono_l _ _ n cross).
      pose proof (Nat.mul_le_mono_r _ _ q bound).
      nia. }
    intros i j hij hj same. split.
    + apply apart; assumption.
    + (* Continue past the origin to get the other direction. *)
      apply apart; [lia |]. rewrite <- same. unfold code.
      replace ((n + i) * q) with (i * q + q * n) by nia.
      rewrite Nat.Div0.mod_add. reflexivity.
Qed.
