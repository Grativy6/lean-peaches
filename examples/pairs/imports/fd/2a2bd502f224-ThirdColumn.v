(* The exceptional allowance three. The two matching initial
   columns collapse to one test on a shift. *)
From Stdlib Require Import Arith PeanoNat ZArith Lia.
Require Import Columns PrimeLoad TurnLength LastFactor.

Definition bill3 (d:nat) := d*(d*d+23).
Definition test m := exists d,d<6*m /\ ~Nat.divide m d /\ Nat.divide (6*m) (bill3 d).

Lemma previous_bill m n d (A:agrees m 2 d n) (B:agrees m 3 d n) :
  Nat.divide (6*m) (bill3 d).
Proof.
  pose proof (proj2 (combine_at n d)) as F.
  destruct A as [u U], B as [v V]. rewrite U,V in F.
  apply cast_div. exists (4*v-(2*Z.of_nat n+Z.of_nat d-1)*u)%Z.
  unfold bill3. rewrite !Nat2Z.inj_mul,Nat2Z.inj_add,Nat2Z.inj_mul.
  change (Z.of_nat 0) with 0%Z. change (Z.of_nat 6) with 6%Z. change (Z.of_nat 23) with 23%Z.
  rewrite Z.sub_0_r,Z.mul_comm,<-F. ring.
Qed.

Lemma bounded m d (M:0<m) (A:~Nat.divide m d) (B:Nat.divide (6*m) (bill3 d)) : test m.
Proof.
  exists (d mod (6*m)). split;[apply Nat.mod_upper_bound;lia|split].
  - intro H. apply A. pose proof (Nat.div_mod d (6*m) ltac:(lia)) as D0.
    rewrite D0 at 1. apply Nat.divide_add_r;[apply Nat.divide_mul_l,Nat.divide_factor_r|exact H].
  - rewrite <-Nat.Lcm0.mod_divide in B|-*. unfold bill3 in *.
    rewrite (Nat.Div0.mul_mod d (d*d+23)) in B.
    rewrite (Nat.Div0.add_mod (d*d) 23),(Nat.Div0.mul_mod d d) in B.
    rewrite (Nat.Div0.mul_mod (d mod (6*m)) _),Nat.Div0.mod_mod,
      (Nat.Div0.add_mod _ 23),(Nat.Div0.mul_mod (d mod (6*m)) (d mod (6*m))),!Nat.Div0.mod_mod.
    exact B.
Qed.

Lemma odd_eight d (O:d mod 2=1) : Nat.divide 8 (bill3 d).
Proof.
  unfold bill3. apply Nat.divide_mul_r. rewrite <-Nat.Lcm0.mod_divide.
  rewrite Nat.Div0.add_mod, Nat.Div0.mul_mod.
  pose proof (Nat.div_mod d 8 ltac:(lia)). pose proof (Nat.div_mod d 2 ltac:(lia)).
  pose proof (Nat.mod_upper_bound d 8 ltac:(lia)).
  assert (H0':d mod 8=1 \/ d mod 8=3 \/ d mod 8=5 \/ d mod 8=7) by lia.
  destruct H0' as [E|[E|[E|E]]];rewrite E;reflexivity.
Qed.

(* If the quotient is odd, h has to be a multiple of four. Moving by h
   then makes the new quotient even while preserving the residue at m. *)
Lemma raise m h d (H:Nat.divide m h) (A:~Nat.divide m d) (O:d mod 2=1)
   (B:Nat.divide (2*h) (bill3 d)) :
    exists z,~Nat.divide m z /\ z mod 2=1 /\ Nat.divide (4*h) (bill3 z).
Proof.
  destruct B as [q Q]. pose proof (Nat.div_mod q 2 ltac:(lia)).
  pose proof (Nat.mod_upper_bound q 2 ltac:(lia)).
  destruct (Nat.eq_dec (q mod 2) 0).
  - exists d. split;[assumption|split;[assumption|]]. exists (q/2). rewrite Q.
    replace q with (2*(q/2)) at 1 by lia. ring.
  - assert (E:q=2*(q/2)+1) by lia.
    assert (R:Nat.divide 4 h).
    { apply (Nat.gauss 4 (2*(q/2)+1)).
      - destruct (odd_eight d O) as [x X]. exists x. nia.
      - rewrite Nat.gcd_comm. exact (RowScale.odd_coprime 2 (q/2)). }
    destruct R as [s S0]. exists (d+h). split.
    + intro X. apply A. rewrite Nat.add_comm in X. exact (Nat.divide_add_cancel_r _ _ _ H X).
    + split.
      * rewrite Nat.Div0.add_mod,O,S0. replace (s*4) with ((s*2)*2) by ring.
        now rewrite Nat.Div0.mod_mul.
      * set (u:=d/2). assert (U:d=2*u+1) by (unfold u;pose proof (Nat.div_mod d 2 ltac:(lia));lia).
        exists (q/2+1+(3*u*u+3*u+6+3*d*s+4*s*s)).
        replace (bill3 (d+h)) with (bill3 d+h*(3*d*d+3*d*h+h*h+23)) by (unfold bill3;ring).
        rewrite Q. rewrite E at 1. rewrite U,S0. ring.
Qed.

Lemma convenient m d (A:~Nat.divide m d) (C:Nat.divide (6*m) (bill3 d)) :
   exists z,~Nat.divide m z /\ Nat.divide (6*m) (bill3 z) /\
          Nat.divide (24*m) (bill3 z*(3*z*z+64)).
Proof.
  destruct (Nat.eq_dec (d mod 2) 0) as [even|odd].
  - exists d. split;[exact A|split;[exact C|]].
    apply Nat.Lcm0.mod_divide in even. destruct even as [t T].
    destruct C as [q Q]. exists (q*(3*t*t+16)). rewrite Q,T. ring.
  - pose proof (Nat.mod_upper_bound d 2 ltac:(lia)).
    replace (6*m) with (2*(3*m)) in C by ring.
    destruct (raise m (3*m) d (Nat.divide_factor_r _ _) A ltac:(lia) C) as (r&I&O&E).
    replace (4*(3*m)) with (2*(6*m)) in E by ring.
    destruct (raise m (6*m) r (Nat.divide_factor_r _ _) I O E) as (z&J&_&F).
    destruct F as [q Q]. exists z. split;[exact J|split].
    + exists (4*q). rewrite Q. ring.
    + exists (q*(3*z*z+64)). rewrite Q. ring.
Qed.

Definition start d := F.bin d 2+11.
Lemma initial_row d :
   (2*diff 2 d (start d)=Z.of_nat (bill3 d))%Z /\
   (24*diff 3 d (start d)=Z.of_nat (bill3 d)*(3*Z.of_nat d*Z.of_nat d+64))%Z.
Proof.
  assert (N:(2*Z.of_nat (start d)+Z.of_nat d+1=Z.of_nat d*Z.of_nat d+23)%Z).
  { pose proof (RowScale.two_count d). unfold start. nia. }
  assert (D2:(2*diff 2 d (start d)=Z.of_nat (bill3 d))%Z).
  { change (2*(r (start d+d) 2-r (start d) 2)=Z.of_nat (bill3 d))%Z.
    rewrite Z.mul_sub_distr_l,!count2,Nat2Z.inj_add. unfold P2.
    replace ((Z.of_nat (start d)+Z.of_nat d)*(Z.of_nat (start d)+Z.of_nat d)
         +(Z.of_nat (start d)+Z.of_nat d)+2-(Z.of_nat (start d)*Z.of_nat (start d)+Z.of_nat (start d)+2))%Z
      with (Z.of_nat d*(2*Z.of_nat (start d)+Z.of_nat d+1))%Z by ring.
    unfold bill3. rewrite N,!Nat2Z.inj_mul,Nat2Z.inj_add,Nat2Z.inj_mul. reflexivity. }
  split;[assumption|].
  pose proof (proj2 (combine_at (start d) d)) as F. rewrite D2 in F.
  replace (2*Z.of_nat (start d)+Z.of_nat d-1)%Z with (Z.of_nat d*Z.of_nat d+21)%Z in F by lia.
  replace ((Z.of_nat d*Z.of_nat d+23)*Z.of_nat d)%Z with (Z.of_nat (bill3 d)) in F by
     (unfold bill3; rewrite !Nat2Z.inj_mul,Nat2Z.inj_add,Nat2Z.inj_mul;
      change (Z.of_nat 23) with 23%Z;ring).
  nia.
Qed.

Theorem iff_three m (P:0<m) : sharp m 3 <-> test m.
Proof.
  split.
  - intros (n&d&W&H). apply (bounded m d P).
    + intro D. exact (H (proj2 (last_test m 3 d n ltac:(lia) W) D)).
    + exact (previous_bill m n d (last_columns m 3 d n W 2 ltac:(lia))
       (last_columns m 3 d n W 3 ltac:(lia))).
  - intros (t&_&A&C). destruct (convenient m t A C) as (d&N&[q Q]&[u U]).
    destruct (initial_row d) as [V W].
    assert (R:agrees m 2 d (start d)).
    { exists (3*Z.of_nat q)%Z. rewrite Q in V. rewrite !Nat2Z.inj_mul in V.
      change (Z.of_nat 6) with 6%Z in V. nia. }
    assert (S0:agrees m 3 d (start d)).
    { exists (Z.of_nat u). apply (f_equal Z.of_nat) in U. rewrite !Nat2Z.inj_mul,Nat2Z.inj_add,!Nat2Z.inj_mul in U.
      change (Z.of_nat 3) with 3%Z in U. change (Z.of_nat 24) with 24%Z in U.
      change (Z.of_nat 64) with 64%Z in U. nia. }
    assert (G:window m 3 d (start d) (3-1)).
    { intros i I. assert (i=0 \/ i=1) by lia. destruct H as [->| ->].
      - now rewrite Nat.add_0_r.
      - rewrite Nat.add_1_r. exact (proj2 (down m 2 d (start d) S0) R). }
    exists (start d),d. split;[exact G|]. intro H. exact (N (proj1 (last_test m 3 d _ ltac:(lia) G) H)).
Qed.
