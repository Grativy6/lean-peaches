(* For a sample at i>=2^q, the denominator 1+b*i can
   consume at most i-2^q of the forced powers of two. *)
From Stdlib Require Import PeanoNat Arith ZArith Lia.
Require Import PolynomialRows SplitRows BlockPacket PacketShape.
Local Open Scope nat_scope.

Lemma smaller j : j<2^j.
Proof. induction j;[vm_compute;lia|]. rewrite Nat.pow_succ_r';lia. Qed.
Lemma strict j (big:2<=j) : j+1<2^j.
Proof. induction big;[vm_compute;lia|]. rewrite Nat.pow_succ_r';lia. Qed.
Lemma valuation q i b (lo:2<=q) (start:2^q<=i) (small:b<=1) :
   ~Nat.divide (2^(i-2^q+1)) (1+b*i).
Proof.
  set (j:=i-2^q).
  assert (form:i=2^q+j) by (unfold j;lia).
  intro bad. assert (pos:0<2^(j+1)) by apply positive.
  destruct b as [|[|b]];[| |lia].
  - change (Nat.divide (2^(j+1)) 1) in bad;apply Nat.divide_1_r in bad.
    rewrite Nat.add_1_r,Nat.pow_succ_r' in bad;lia.
  - replace (1+1*i) with (2^q+(j+1)) in bad by lia.
    destruct (le_lt_dec (j+1) q) as [le|lt].
    + assert (cut:Nat.divide (2^(j+1)) (2^q)).
      { replace q with (j+1+(q-(j+1))) by lia.
        rewrite (Nat.pow_add_r 2 (j+1) (q-(j+1)));apply Nat.divide_factor_l. }
      pose proof (Nat.divide_add_cancel_r _ _ _ cut bad) as dj.
      pose proof (Nat.divide_pos_le _ (j+1) ltac:(lia) dj).
      pose proof (smaller (j+1));lia.
    + pose proof (strict j ltac:(lia)).
      pose proof (grow q j ltac:(lia)).
      pose proof (Nat.divide_pos_le _ (2^q+(j+1)) ltac:(lia) bad) as v.
      rewrite Nat.add_1_r,Nat.pow_succ_r' in v;lia.
Qed.

Theorem payment q i b x u (lo:2<=q) (start:2^q<=i) (small:b<=1)
   (eq:(1+b*i)*x=2^i*u) : Nat.divide (2^(2^q)) x.
Proof.
  assert (no:~(bits (i-2^q+1) | Z.of_nat (1+b*i))%Z).
  { unfold bits;change (2%Z) with (Z.of_nat 2);rewrite <-Nat2Z.inj_pow,cast.
    exact (valuation _ _ _ lo start small). }
  destruct (far _ _ no) as [nz cap].
  rewrite <-cast,Nat2Z.inj_pow.
  apply (strip (Z.of_nat (1+b*i)) (Z.of_nat x) (2^q) i nz);[lia|].
  rewrite <-Nat2Z.inj_mul,eq,Nat2Z.inj_mul,Nat2Z.inj_pow;apply Z.divide_factor_l.
Qed.

Theorem cover m q t (lo:2<=q) (fit:t<=limit m q) (bound:t<=2^(2^q))
    (input:supplied m q) : full m t.
Proof.
  destruct input as [c data]. assert (one:forall b,b<=1 -> exact (row b m t)).
  { intros b small. destruct (data b t small fit) as [ok|[i [x [u [start [_ [_ [xp [lt [eq _]]]]]]]]]].
    - exact ok.
    - pose proof (Nat.divide_pos_le _ _ xp (payment _ _ _ _ _ lo start small eq));lia. }
  split;apply one;lia.
Qed.
Theorem band m (late:28<=m) (near:m<2^(Nat.log2 m)+Nat.log2 m)
    (input:supplied m (Nat.log2 m)) t (fit:t<=limit m (Nat.log2 m)) :
    full m t.
Proof.
  pose proof (wide m late).
  exact (cover m (Nat.log2 m) t ltac:(lia) fit
    (Nat.le_trans _ _ _ fit (grow (m-Nat.log2 m+1) (2^(Nat.log2 m)) ltac:(lia))) input).
Qed.
