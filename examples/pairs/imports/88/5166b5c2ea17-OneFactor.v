(* A divisor of the geometric sum has residue one. Fermat for base
   two follows from the binomial rows that are already in the basket. *)
From Stdlib Require Import PeanoNat Arith ZArith Lia.
Require Import ResidueRow AllExponents IntegerShifts.
Local Open Scope Z_scope.
Definition two k := 2^Z.of_nat k.
Definition cycle q k := (q|two k-1).

Lemma middle q k (prime:D.prime q) (small:(k<q)%nat) :
    (Z.of_nat q | amount q k-1).
Proof.
  induction k;[change (Z.of_nat q|0);apply Z.divide_0_r|].
  unfold amount;cbn [R.ways];rewrite Nat2Z.inj_add.
  replace (Z.of_nat (R.ways q k)+Z.of_nat (F.bin q (S k))-1)
    with ((amount q k-1)+Z.of_nat (F.bin q (S k))) by (unfold amount;ring).
  apply Z.divide_add_r;[apply IHk;lia|]. apply AllExponents.cast_div,F.primeGap;auto;lia.
Qed.
Lemma fermat q (prime:D.prime q) : (Z.of_nat q|two q-2).
Proof.
  destruct q as [|k];[destruct prime;lia|].
  pose proof (R.all (S k)) as e. cbn [R.ways] in e. rewrite F.edge in e.
  apply (f_equal Z.of_nat) in e. unfold OddArithmetic.power in e;rewrite Nat2Z.inj_add,Nat2Z.inj_pow in e.
  pose proof (middle (S k) k prime ltac:(lia)) as m. unfold amount in m.
  unfold two. change (Z.of_nat (S k)|Z.of_nat 2^Z.of_nat (S k)-2).
  rewrite <-e. change (Z.of_nat 1) with 1.
  replace (Z.of_nat (R.ways (S k) k)+1-2) with (Z.of_nat (R.ways (S k) k)-1) by lia;exact m.
Qed.
Lemma even_cancel q (prime:D.prime q) (ne:q<>2%nat) :
    cycle (Z.of_nat q) (q-1).
Proof.
  pose proof (proj1 prime) as high.
  pose proof (fermat q prime) as e.
  assert (unit:Z.gcd (Z.of_nat q) 2=1).
  { rewrite Z.gcd_comm,<-Z.gcd_mod by lia.
    assert (v:Z.of_nat q mod 2=1).
    { pose proof (Z.mod_pos_bound (Z.of_nat q) 2 ltac:(lia)).
      destruct (Z.eq_dec (Z.of_nat q mod 2) 0) as [z|z];[|lia].
      apply Z.mod_divide in z;[|lia]. change (Z.of_nat 2|Z.of_nat q) in z.
      apply AllExponents.cast_div in z;destruct (proj2 prime _ z);lia. }
    rewrite v;reflexivity. }
  unfold cycle,two. apply (Z.gauss _ 2);[|exact unit].
  unfold two in e.
  replace (Z.of_nat q) with (Z.succ (Z.of_nat (q-1))) in e at 2 by lia.
  rewrite Z.pow_succ_r in e by lia.
  replace (2*(2^Z.of_nat (q-1)-1)) with (2*2^Z.of_nat (q-1)-2) by ring;exact e.
Qed.

Lemma two_plus a b : two (a+b)=two a*two b.
Proof. unfold two;rewrite Nat2Z.inj_add,Z.pow_add_r by lia;reflexivity. Qed.
Lemma multiple q k m (h:cycle q k) : cycle q (m*k).
Proof.
  induction m;[change (q|0);apply Z.divide_0_r|].
  rewrite Nat.mul_succ_l. unfold cycle;rewrite two_plus.
  replace (two (m*k)*two k-1) with ((two (m*k)-1)*two k+(two k-1)) by ring.
  apply Z.divide_add_r;[apply Z.divide_mul_l;exact IHm|exact h].
Qed.
Lemma combine q k j (pos:(0<k)%nat) (a:cycle q k) (b:cycle q j) : cycle q (Nat.gcd k j).
Proof.
  destruct (Nat.gcd_bezout_pos k j pos) as [x [y e]].
  pose proof (multiple _ _ x a) as ha. pose proof (multiple _ _ y b) as hb.
  rewrite e in ha. unfold cycle in *;rewrite two_plus in ha.
  replace (two (Nat.gcd k j)-1) with
   ((two (Nat.gcd k j)*two (y*j)-1)-two (Nat.gcd k j)*(two (y*j)-1)) by ring.
  apply Z.divide_sub_r;[assumption|now apply Z.divide_mul_r].
Qed.

Lemma geom a m : exists H:Z, two (a*m)-1=(two a-1)*H /\ (two a-1 | H-Z.of_nat m).
Proof.
  induction m as [|m [h [eq part]]].
  - exists 0;rewrite Nat.mul_0_r;split;[ring_simplify;reflexivity|apply Z.divide_0_r].
  - rewrite Nat.mul_succ_r,two_plus,Nat2Z.inj_succ.
    exists (h*two a+1);split.
    + replace (two (a*m)) with ((two a-1)*h+1) by lia. ring.
    + replace (h*two a+1-Z.succ (Z.of_nat m)) with ((h-Z.of_nat m)+h*(two a-1)) by ring.
      apply Z.divide_add_r;[exact part|apply Z.divide_factor_r].
Qed.

Require PrimeLabel.
Lemma unit_power g p e (prime:D.prime p) (no:~Nat.divide p g) : Nat.gcd g (p^e)=1%nat.
Proof.
  set (u:=Nat.gcd g (p^e)).
  pose proof (Nat.gcd_divide_r g (p^e)) as r;fold u in r.
  destruct (Nat.le_gt_cases u 1) as [small|big].
  - destruct r as [t q]. pose proof (proj1 prime).
    pose proof (Nat.pow_nonzero p e ltac:(lia));nia.
  - exfalso. apply no. apply (Nat.divide_trans p u).
    + now apply (PrimeLabel.factor_power p u e).
    + apply Nat.gcd_divide_l.
Qed.

Lemma geometric_prime p a e H q (pr:D.prime p) (pa:(0<a)%nat)
    (safe:two a-1<Z.of_nat p)
    (eq:two (a*p^e)-1=(two a-1)*H) (rem:(two a-1|H-Z.of_nat (p^e)))
    (prime:D.prime q) (div:(Z.of_nat q|H)) : Nat.divide p (q-1).
Proof.
  pose proof (proj1 pr) as ip.
  assert (nz:(0<a*p^e)%nat).
  { pose proof (Nat.pow_nonzero p e ltac:(lia)). nia. }
  assert (cy:cycle (Z.of_nat q) (a*p^e)).
  { unfold cycle;rewrite eq;now apply Z.divide_mul_r. }
  assert (odd:q<>2%nat).
  { intro q2;subst q. unfold cycle,two in cy.
    replace (Z.of_nat (a*p^e)) with (Z.succ (Z.of_nat (a*p^e)-1)) in cy by lia.
    rewrite Z.pow_succ_r in cy by lia;change (Z.of_nat 2) with 2 in cy.
    destruct cy as [m M];lia. }
  destruct (Nat.eq_dec ((q-1) mod p)%nat O) as [ok|bad].
  - now apply Nat.Lcm0.mod_divide.
  - exfalso.
    set (g:=Nat.gcd (a*p^e) (q-1)).
    assert (u:Nat.gcd g (p^e)=1%nat).
    { apply unit_power;[assumption|]. intro h;apply bad,Nat.Lcm0.mod_divide.
      exact (Nat.divide_trans _ _ _ h (Nat.gcd_divide_r _ _)). }
    assert (ga:Nat.divide g a).
    { apply (Nat.gauss g (p^e));[rewrite Nat.mul_comm;apply Nat.gcd_divide_l|exact u]. }
    assert (short:cycle (Z.of_nat q) a).
    { destruct ga as [k h].
      pose proof (combine _ _ _ nz cy (even_cancel q prime odd)) as together.
      fold g in together. rewrite h. exact (multiple _ _ k together). }
    assert (qp:Nat.divide q (p^e)).
    { apply AllExponents.cast_div.
      replace (Z.of_nat (p^e)) with (H-(H-Z.of_nat (p^e))) by ring.
      apply Z.divide_sub_r;[exact div|]. exact (Z.divide_trans _ _ _ short rem). }
    destruct (proj2 pr q (D.primePower _ _ _ prime qp)) as [small|same].
    + pose proof (proj1 prime);lia.
    + subst q.
      assert (pos:0<two a-1).
      { unfold two. pose proof (Z.pow_le_mono_r 2 1 (Z.of_nat a) ltac:(lia) ltac:(lia)).
        change (2<=2^Z.of_nat a) in H0;lia. }
      pose proof (Z.divide_pos_le _ _ pos short);lia.
Qed.

Definition good p H := forall x,0<x -> (x|H) -> (Z.of_nat p|x-1).
Theorem all_factors p a e H (pr:D.prime p) (pa:(0<a)%nat)
    (safe:two a-1<Z.of_nat p)
    (eq:two (a*p^e)-1=(two a-1)*H) (rem:(two a-1|H-Z.of_nat (p^e))) :
    good p H.
Proof.
  assert (aux:forall x:nat,(0<x)%nat -> (Z.of_nat x|H) -> (Z.of_nat p|Z.of_nat x-1)).
  { induction x as [x ih] using lt_wf_ind;intros pos div.
    destruct (Nat.eq_dec x 1) as [->|other];[apply Z.divide_0_r|].
    destruct (D.prime_factor x ltac:(lia)) as [q [prime dv]].
    pose proof (geometric_prime p a e H q pr pa safe eq rem prime
      (Z.divide_trans _ _ _ (proj1 (AllExponents.cast_div _ _) dv) div)) as q1.
    pose proof (proj1 prime).
    apply AllExponents.cast_div in q1;rewrite Nat2Z.inj_sub in q1 by lia.
    destruct dv as [r xr]. subst x.
    assert (r1:(Z.of_nat p|Z.of_nat r-1)).
    { apply ih;[nia|nia|]. rewrite Nat2Z.inj_mul in div.
      exact (Z.divide_trans _ _ _ (Z.divide_factor_l _ _) div). }
    rewrite Nat2Z.inj_mul.
    replace (Z.of_nat r*Z.of_nat q-1) with
      ((Z.of_nat r-1)*Z.of_nat q+(Z.of_nat q-1)) by ring.
    apply Z.divide_add_r;[now apply Z.divide_mul_l|exact q1]. }
  intros x pos div. replace x with (Z.of_nat (Z.to_nat x)) by lia.
  apply aux;[lia|now rewrite Z2Nat.id by lia].
Qed.
