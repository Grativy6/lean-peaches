From Stdlib Require Import Arith ZArith Lia.
Require Import BlockPacket PacketShape.
Local Open Scope nat_scope.

Theorem doubled n r t u w c (odd:(snd c mod 2=1)%Z)
    (form:t=2^n*w+u) (paid:square n w u c) (enough:2*r<=n)
    (last:Nat.divide (2^r) t) : Nat.divide (2^(2*r)) w.
Proof.
  assert (part:Nat.divide (2^r) u).
  { apply (Nat.divide_add_cancel_r _ (2^n*w));[|now rewrite <-form].
    apply Nat.divide_mul_l. replace n with (r+(n-r)) by lia.
    rewrite Nat.pow_add_r. apply Nat.divide_factor_l. }
  apply cast in part. destruct part as [y uform].
  apply cast. apply (odd_cancel _ _ _ odd).
  assert (multiple:Nat.divide (2^(2*r)) (2^n)).
  { replace n with (2*r+(n-2*r)) by lia. rewrite Nat.pow_add_r;apply Nat.divide_factor_l. }
  apply cast in multiple.
  replace (snd c*Z.of_nat w)%Z with (fst c*Z.of_nat u*Z.of_nat u-
      (fst c*Z.of_nat u*Z.of_nat u-snd c*Z.of_nat w))%Z by ring.
  apply Z.divide_sub_r.
  - replace (2*r) with (r+r) by lia;rewrite Nat.pow_add_r,Nat2Z.inj_mul,uform.
    exists (fst c*y*y)%Z;ring.
  - exact (Z.divide_trans _ _ _ multiple paid).
Qed.

Lemma price m q t s u w c (late:28<=m) (low:2<=q) (qlo:q<=s) (top:s<=Nat.log2 m)
    (odd:(snd c mod 2=1)%Z) (form:t=lengthAt m s*w+u)
    (paid:square (m-s) w u c) (live:0<w) (cap:w<2^(s-q+1))
    r (last:Nat.divide (2^r) t) :
    q+2*r<=s /\ Nat.divide (2^(2*r)) w.
Proof.
  pose proof (wide m late).
  assert (step:forall j,j<=r -> 2*j<=m-s -> q+2*j<=s /\ Nat.divide (2^(2*j)) w).
  { intros j le hi.
    assert (dj:Nat.divide (2^j) t).
    { apply Nat.divide_trans with (m:=2^r);[|exact last].
      replace r with (j+(r-j)) by lia;rewrite Nat.pow_add_r;apply Nat.divide_factor_l. }
    pose proof (doubled _ j t _ w c odd form paid hi dj) as dw.
    pose proof (from_power (2*j) (s-q+1)
      (Nat.le_lt_trans _ _ _ (Nat.divide_pos_le _ _ live dw) cap));split;[lia|assumption]. }
  specialize (step (Nat.min r s) ltac:(lia) ltac:(lia)).
  assert (r<=s) by lia. now rewrite Nat.min_l in step by lia.
Qed.

Theorem digit_test m q t r (late:28<=m) (lo:2<=q) (hi:q<=Nat.log2 m)
    (fit:t<=limit m q) (bits:Nat.divide (2^r) t) (supply:supplied m q)
    (loss:~full m t) : exists s,test m q r t s.
Proof.
  destruct supply as [c all].
  assert (miss:exists b,b<=1 /\ exists i x u,packet c m q b t i x u).
  { destruct (all 0 t ltac:(lia) fit) as [left|one];[|exists 0;auto].
    destruct (all 1 t ltac:(lia) fit) as [right|two];[|exists 1;auto].
    exfalso;apply loss;split;assumption. }
  destruct miss as [b [sb [i [x [u h]]]]].
  destruct (unpack c m q b t i x u late lo sb fit h) as [w path].
  unfold route in path;cbv zeta in path.
  destruct path as [a [z [l [cap [pu [twice [form [win [odd eq]]]]]]]]].
  exists (Nat.log2 i);split;[exact win|].
  rewrite <- (Nat.div_unique t (lengthAt m (Nat.log2 i)) w u ltac:(lia) form).
  exact (price m q t _ u w _ late lo a z odd form eq l cap r bits).
Qed.

Theorem budget m q t r (late:28<=m) (lo:2<=q) (hi:q<=Nat.log2 m)
    (fit:t<=limit m q) (bits:Nat.divide (2^r) t) (supply:supplied m q)
    (enough:Nat.log2 m<q+2*r) : full m t.
Proof.
  destruct supply as [c all].
  assert (side:forall b,b<=1 -> exact (row b m t)).
  { intros b sb. destruct (all b t sb fit) as [yes|[i [x [u h]]]];[exact yes|].
    destruct (unpack c m q b t i x u late lo sb fit h) as [w path].
    unfold route in path;cbv zeta in path.
    destruct path as [a [z [l [cap [pu [twice [form [win [odd eq]]]]]]]]].
    pose proof (price m q t _ u w _ late lo a z odd form eq l cap r bits);lia. }
  split;apply side;lia.
Qed.
