From Stdlib Require Import List Arith PeanoNat Lia.
Require FlatRoster DeeperRows VoteOverlap.
Import ListNotations.
From Stdlib Require Import Bool.
Require Import FirstCatch PrimeWalk ColumnRead SixAddresses.
Require Import MenuBounds BlockReader CentralSize PascalMultiple PowerRoom.

(* For 2n/3 < p <= n the bottom digits are n-p and 2(n-p).
   Neither the low digit nor the leading 1 out of 2 contributes a carry. *)
Lemma silent n p (h:3<=n) (a:2*n<3*p) (b:p<=n) (pr:D.prime p) :
    ~Nat.divide p (middle n).
Proof.
  assert (x:1*p+(n-p)=n) by lia.
  assert (q:(n+n)/p=2 /\ (n+n) mod p=2*(n-p)).
  { replace (n+n) with (2*(n-p)+2*p) by lia.
    rewrite Nat.div_add,Nat.div_small,Nat.Div0.mod_add,Nat.mod_small;lia. }
  pose proof (B.digit p (n+n) 1 (n-p) pr ltac:(lia)) as E.
  rewrite x,(proj1 q),(proj2 q) in E. unfold middle;rewrite E.
  intros [d|d];[exact (cannot p 2 1 pr ltac:(lia) ltac:(lia) d)|
    exact (cannot p (2*(n-p)) (n-p) pr ltac:(lia) ltac:(lia) d)].
Qed.
Lemma strip n xs L (h:3<=n)
    (ok:forall p,In p xs -> 2*n<3*p /\ p<=n /\ D.prime p)
    (d:Nat.divide (middle n) (L*D.prodAll xs)) : Nat.divide (middle n) L.
Proof.
  induction xs as [|p xs IH].
  - cbn [D.prodAll] in d;rewrite Nat.mul_1_r in d;easy.
  - apply IH;[intros q e;apply ok;right;easy|].
    destruct (ok _ (or_introl eq_refl)) as [a [b pr]].
    apply (Nat.gauss _ p).
    + cbn [D.prodAll] in d. replace (p*(L*D.prodAll xs)) with (L*(p*D.prodAll xs)) by ring;easy.
    + destruct (proj2 pr _ (Nat.gcd_divide_r (middle n) p)) as [e|e];[exact e|].
      pose proof (Nat.gcd_divide_l (middle n) p) as x. rewrite e in x.
      exfalso;exact (silent _ _ h a b pr x).
Qed.

Lemma cover_high n p k (pr:D.prime p) (le:p^k<=2*n)
    (gt:Nat.sqrt (2*n)<p) : k<=1.
Proof.
  destruct (le_dec k 1);[easy|].
  pose proof (Nat.sqrt_spec (2*n) ltac:(lia)) as H.
  pose proof (proj1 pr).
  pose proof (Nat.pow_le_mono_r p 2 k ltac:(lia) ltac:(lia)) as U.
  rewrite Nat.pow_2_r in U;nia.
Qed.

Theorem upper_limit n (big:2048<=n) (no:2*n<after (after n)) :
    middle n <= (2*n)^Nat.sqrt (2*n)*4^(2*n/3).
Proof.
  set (K:=Nat.sqrt (2*n)).
  set (v:=2*n/3).
  set (q:=Nat.min (after n) (2*n)).
  assert (h:3<=n) by lia.
  assert (V:3*v<=2*n<3*(v+1)).
  { unfold v. pose proof (Nat.div_mod (2*n) 3 ltac:(lia)).
    pose proof (Nat.mod_upper_bound (2*n) 3 ltac:(lia));lia. }
  destruct (supply K (2*n) ltac:(lia)) as [M [[mp ms] small]].
  destruct (primeRange v n ltac:(lia)) as [xs [row inX]].
  set (L:=M*q*prod v).
  assert (d:Nat.divide (middle n) L).
  { apply (strip n xs L h).
    - intros p mem. specialize (inX p mem);intuition lia.
    - apply carries;[lia|]. intros j [a b].
      apply all_powers;[easy|]. intros p k pr yes.
      assert (size:p^k<=2*n) by (pose proof (Nat.divide_pos_le _ _ a yes);lia).
      destruct (le_dec p K) as [lo|hi].
      + apply Nat.divide_mul_l,Nat.divide_mul_l,Nat.divide_mul_l,small;[pose proof (proj1 pr);lia|easy].
      + pose proof (cover_high n p k pr size ltac:(unfold K in hi;lia)).
        destruct k as [|[|k]];[apply Nat.divide_1_l| |lia].
        rewrite Nat.pow_1_r in size |- *.
        destruct (le_dec p n) as [early|late].
        * assert (m:In p (primes n)) by (apply prime_in;easy).
          rewrite row in m. apply in_app_or in m. destruct m as [X|Y].
          -- apply Nat.divide_mul_r,D.hitProd;easy.
          -- apply Nat.divide_mul_l,Nat.divide_mul_r,D.hitProd;easy.
        * destruct (soon n) as [_ [_ first]]. specialize (first p ltac:(lia) pr).
          assert (e:p=q).
          { unfold q. destruct (Nat.eq_dec p (after n));[lia|].
            pose proof (proj2 (proj2 (soon (after n))) p ltac:(lia) pr);lia. }
          rewrite e;apply Nat.divide_mul_l,Nat.divide_mul_l,Nat.divide_factor_r. }
  assert (ql:0<q<=2*n) by (unfold q;pose proof (proj1 (soon n));lia).
  assert (pos:0<prod v) by (apply D.posProd;intros p t;apply prime_in in t;easy).
  apply Nat.le_trans with L.
  - apply Nat.divide_pos_le;[unfold L;nia|easy].
  - unfold L. apply Nat.mul_le_mono;[|apply primorial].
    change (M*q<=(2*n)^K).
    assert (posK:K<>0) by (unfold K;pose proof (Nat.sqrt_spec (2*n) ltac:(lia));nia).
    replace K with (S (K-1)) at 1 by lia. rewrite Nat.pow_succ_r',Nat.mul_comm.
    apply Nat.mul_le_mono;easy.
Qed.
Theorem twice_big n (big:2048<=n) : after (after n)<=2*n.
Proof.
  destruct (le_dec (after (after n)) (2*n)) as [a|a];[easy|].
  pose proof (upper_limit n big ltac:(lia)) as K.
  pose proof (Nat.mul_le_mono_l _ _ (S (n+n)) K).
  pose proof (middle_floor n). pose proof (height n big);lia.
Qed.

Lemma bracket n a b : n<a -> a<b -> b<=2*n ->
    primeb a=true -> primeb b=true -> after (after n)<=2*n.
Proof.
  intros h k e p q;apply primal in p,q.
  pose proof (proj2 (proj2 (soon n)) a h p).
  pose proof (proj2 (proj2 (soon (after n))) b ltac:(lia) q);lia.
Qed.

Theorem double : twoAfter.
Proof.
  intros n lo. destruct (le_dec 2048 n) as [big|small];[apply twice_big;easy|].
  destruct (lt_dec n 7) as [h|h7];[apply (bracket n 7 11);[lia|lia|lia|vm_compute;easy|vm_compute;easy]|].
  destruct (lt_dec n 11) as [h|h11];[apply (bracket n 11 13);[lia|lia|lia|vm_compute;easy|vm_compute;easy]|].
  destruct (lt_dec n 17) as [h|h17];[apply (bracket n 17 19);[lia|lia|lia|vm_compute;easy|vm_compute;easy]|].
  destruct (lt_dec n 29) as [h|h29];[apply (bracket n 29 31);[lia|lia|lia|vm_compute;easy|vm_compute;easy]|].
  destruct (lt_dec n 47) as [h|h47];[apply (bracket n 47 53);[lia|lia|lia|vm_compute;easy|vm_compute;easy]|].
  destruct (lt_dec n 83) as [h|h83];[apply (bracket n 83 89);[lia|lia|lia|vm_compute;easy|vm_compute;easy]|].
  destruct (lt_dec n 157) as [h|h157];[apply (bracket n 157 163);[lia|lia|lia|vm_compute;easy|vm_compute;easy]|].
  destruct (lt_dec n 311) as [h|h311];[apply (bracket n 311 313);[lia|lia|lia|vm_compute;easy|vm_compute;easy]|].
  destruct (lt_dec n 617) as [h|h617];[apply (bracket n 617 619);[lia|lia|lia|vm_compute;easy|vm_compute;easy]|].
  destruct (lt_dec n 1229) as [h|h1229];[apply (bracket n 1229 1231);[lia|lia|lia|vm_compute;easy|vm_compute;easy]|].
  destruct (lt_dec n 2441) as [h|h2441];[apply (bracket n 2441 2447);[lia|lia|lia|vm_compute;easy|vm_compute;easy]|].
  lia.
Qed.
Theorem all_ranges N b c : tagged N b c <->
    lower N<=b /\ (0<N -> 1<=c /\ pi N+1<=b+c).
Proof. exact (trade double N b c). Qed.
Print Assumptions all_ranges.
