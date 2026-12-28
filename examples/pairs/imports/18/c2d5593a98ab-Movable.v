From Stdlib Require Import PeanoNat ZArith Arith Lia.
Require Import OddArithmetic RowScale ShortPrice MiddleRow HalfSpan RatioGap Reference.
Open Scope Z_scope.
Local Abbreviation z := Z.of_nat.

Ltac pos := repeat first [apply Z.mul_nonneg_nonneg | apply Z.pow_nonneg]; lia.

Lemma step_credit a u i : (959<=a)%nat -> credit a u i -> credit (S a) u (S i).
Proof.
 intros h prev.
 pose proof (Z.pow_le_mono_l (101*z (ref a)) (15*z (ref (S a))) 2
    ltac:(split; [lia|exact (growth a h)])) as sq.
 unfold credit,left,right in *.
 apply (proj2 (Z.mul_lt_mono_pos_l (15^2) _ _ ltac:(lia))).
 rewrite !Nat2Z.inj_succ, !Z.pow_succ_r by lia.
 apply Z.le_lt_trans with
    ((19^z i*(256*1024^z a*121^z u))*(16*27*101^2*(z a)^2)).
 - replace (15^2*(19*19^z i*(256*Z.succ (z a)^2*(1024*1024^z a)*121^z u)))
     with ((19^z i*(256*1024^z a*121^z u))*(19*1024*15^2*(z a+1)^2))
     by (unfold Z.succ;ring).
   apply Z.mul_le_mono_nonneg_l; [pos|apply price;lia].
 - apply Z.lt_le_trans with ((16*27*101^2)*(16^z i * ((z (ref a))^2*27^z a*12^z u))).
   + replace ((19^z i*(256*1024^z a*121^z u))*(16*27*101^2*z a^2))
      with ((16*27*101^2)*(19^z i*(256*z a^2*1024^z a*121^z u))) by ring.
     apply (proj1 (Z.mul_lt_mono_pos_l (16*27*101^2) _ _ ltac:(lia))). exact prev.
   + replace (16*27*101^2*(16^z i*(z (ref a)^2*27^z a*12^z u)))
      with ((16*16^z i*(27*27^z a)*12^z u)*(101*z (ref a))^2) by ring.
     apply Z.le_trans with ((16*16^z i*(27*27^z a)*12^z u)*(15*z (ref (S a)))^2).
     * apply Z.mul_le_mono_nonneg_l; [pos|exact sq].
     * apply Z.eq_le_incl. ring.
Qed.
Lemma earn a u : (959<=a)%nat -> quiet a u -> forall i,credit (a+i) u i.
Proof.
 intros h q i. induction i as [|i ih].
 - rewrite Nat.add_0_r. unfold credit. change (1*left a u<1*right a u).
   rewrite !Z.mul_1_l. exact q.
 - rewrite Nat.add_succ_r. apply step_credit;auto;lia.
Qed.

Lemma spend a u : credit a u 14 -> quiet a (S u).
Proof.
 intro h. unfold credit,left,right in h. unfold quiet,left,right.
 apply (proj2 (Z.mul_lt_mono_pos_l (16^14) _ _ ltac:(apply Z.pow_pos_nonneg;lia))).
 rewrite !Nat2Z.inj_succ,!Z.pow_succ_r by lia.
 apply Z.le_lt_trans with (12*19^14*(256*z a^2*1024^z a*121^z u)).
 - replace (16^14*(256*z a^2*1024^z a*(121*121^z u)))
      with (121*16^14*(256*z a^2*1024^z a*121^z u)) by ring.
   apply Z.mul_le_mono_nonneg_r; [pos|apply Z.leb_le;vm_compute;reflexivity].
 - rewrite <- Z.mul_assoc.
   replace (16^14*(z (ref a)^2*27^z a*(12*12^z u))) with
     (12*(16^14*(z (ref a)^2*27^z a*12^z u))) by ring.
   apply (proj1 (Z.mul_lt_mono_pos_l 12 _ _ ltac:(lia))). exact h.
Qed.

Lemma glide a i : (959+14*i<=a)%nat -> quiet a (64+i).
Proof.
 revert a. induction i as [|i ih]; intros a h.
 - pose proof (earn 959 64 (le_n _) seed (a-959)) as b.
   replace (959+(a-959))%nat with a in b by lia.
   unfold credit in b. rewrite Nat.add_0_r. unfold quiet.
   apply (proj2 (Z.mul_lt_mono_pos_l (16^z (a-959)) _ _ ltac:(apply Z.pow_pos_nonneg;lia))).
   eapply Z.le_lt_trans;[|exact b].
   apply Z.mul_le_mono_nonneg_r;[unfold left;pos|apply Z.pow_le_mono_l;lia].
 - pose proof (spend _ _ (earn (a-14) (64+i) ltac:(lia) (ih (a-14)%nat ltac:(lia)) 14)) as b.
   replace (a-14+14)%nat with a in b by lia. rewrite Nat.add_succ_r. exact b.
Qed.

Lemma barred a d u k : a=S k -> (5*u<=a)%nat -> (d<=a+u)%nat ->
  quiet a u -> ~hit (2*a+d) k.
Proof.
 intros eq hu hd limit hit0.
 pose proof (compare a d u k eq hu hd hit0) as h.
 pose proof (Nat.div_mod d 2 ltac:(lia)).
 pose proof (tilt a u (d/2) ltac:(lia)) as t.
 unfold power in h. apply (proj1 (Nat2Z.inj_le _ _)) in h,t.
 rewrite !Nat2Z.inj_mul,!Nat2Z.inj_pow,Nat2Z.inj_add in h.
 rewrite !Nat2Z.inj_mul,!Nat2Z.inj_pow in t.
 change (z 16) with 16 in h. change (z 11) with 11 in h. change (z 2) with 2 in h.
 change (z 27) with 27 in t. change (z 256) with 256 in t. change (z 16) with 16 in t.
 change (z 3) with 3 in t. change (z 2) with 2 in t.
 set (b:=z (F.bin (2*a+u) (d/2))) in *.
 apply (Z.lt_irrefl (left a u)). eapply Z.lt_le_trans;[exact limit|].
 unfold left,right.
 assert (sq:(16^z u*z (ref a))^2 <= (16*z a*11^z u*2^(z a+z u)*b)^2).
 { apply Z.pow_le_mono_l. split; [pos|exact h]. }
 apply (proj2 (Z.mul_le_mono_pos_r _ _ (64^z u) ltac:(apply Z.pow_pos_nonneg;lia))).
 assert (mul16:(16^z u)^2=4^z u*64^z u).
 { rewrite <-Z.pow_mul_r by lia. rewrite (Z.mul_comm (z u) 2),Z.pow_mul_r by lia.
   rewrite <-Z.pow_mul_l. reflexivity. }
 replace (z (ref a)^2*27^z a*12^z u*64^z u) with
    ((16^z u*z (ref a))^2*27^z a*3^z u).
 2:{ rewrite Z.pow_mul_l,mul16. change 12 with (4*3). rewrite (Z.pow_mul_l 4 3). ring. }
 eapply Z.le_trans.
 - apply Z.mul_le_mono_nonneg_r;[pos|].
   apply Z.mul_le_mono_nonneg_r;[pos|exact sq].
 - replace ((16*z a*11^z u*2^(z a+z u)*b)^2*27^z a*3^z u)
     with ((256*z a^2*121^z u*4^(z a)*4^(z u))*(b^2*27^(z a)*3^(z u))).
   2:{ rewrite Z.pow_add_r by lia. rewrite !Z.pow_mul_l.
       rewrite <- !Z.pow_mul_r by lia.
       rewrite (Z.mul_comm (z a) 2),(Z.mul_comm (z u) 2),!Z.pow_mul_r by lia.
       change (2^2) with 4. change (11^2) with 121. ring. }
   apply Z.le_trans with ((256*z a^2*121^z u*4^(z a)*4^(z u))*(256^(z a)*16^(z u))).
   + apply Z.mul_le_mono_nonneg_l;[pos|exact t].
   + change 1024 with (4*256). change 64 with (4*16).
     rewrite (Z.pow_mul_l 4 256),(Z.pow_mul_l 4 16). apply Z.eq_le_incl. ring.
Qed.

Local Close Scope Z_scope.
Definition extra k := Nat.max ((k+14)/18) ((k-202)/14).
Definition endRow k := 3*k+13+extra k.
Ltac floors k :=
 pose proof (Nat.div_mod (k+14) 18 ltac:(lia));
 pose proof (Nat.mod_upper_bound (k+14) 18 ltac:(lia));
 pose proof (Nat.div_mod (k-202) 14 ltac:(lia));
 pose proof (Nat.mod_upper_bound (k-202) 14 ltac:(lia)).
Lemma large k n : 958<=k -> 2*k+1<n -> n<=endRow k -> ~hit n k.
Proof.
 intros h low high. unfold endRow,extra in high. floors k.
 pose proof (Nat.div_mod (k-958) 14 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (k-958) 14 ltac:(lia)).
 set (i:=(k-958)/14) in *.
 assert (ready:quiet (k+1) (64+i)) by (apply glide;lia).
 assert (lim:5*(64+i)<=k+1) by lia.
 replace n with (2*(k+1)+(n-2*(k+1))) by lia.
 apply (barred (k+1) (n-2*(k+1)) (64+i) k ltac:(lia) lim ltac:(lia) ready).
Qed.
