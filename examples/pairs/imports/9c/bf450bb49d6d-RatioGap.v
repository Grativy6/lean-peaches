From Stdlib Require Import Arith PeanoNat Lia.
Require Import OddArithmetic RowScale ShortPrice MiddleRow HalfSpan.
Open Scope nat_scope.

Lemma obstruction a d e : 0<a -> Nat.divide (power e) (block a d) ->
    power e<=(2*a+d)*(power (d+1)*F.bin (a+d) (d/2)).
Proof.
 intros h dv. destruct (halves a d) as [M [T [_ [pos [eq up]]]]].
 apply Nat.le_trans with ((2*a+d)*T);[|apply Nat.mul_le_mono_l;exact up].
 apply (remove_odd (2*a+d) a e T ltac:(lia) pos). rewrite <-eq. apply Nat.divide_mul_l;auto.
Qed.

Lemma count_bound a d k : a=S k -> hit (2*a+d) k ->
   ways (2*a+d) k <= (2*a+d)*(power d*F.bin (a+d) (d/2)).
Proof.
 intros eq [_ [b p]]. subst a.
 pose proof (identity k d) as u. rewrite p,<-du in u.
 assert (le:S b<=2*S k+d).
 { apply (proj2 (Nat.pow_le_mono_r_iff 2 _ _ ltac:(lia))). unfold power in u. lia. }
 assert (dv:Nat.divide (power (S b)) (block (S k) d)).
 { pose proof (big_dvd _ _ le) as m. rewrite <-u in m.
   apply (Nat.divide_add_cancel_r _ _ _ (Nat.divide_refl _) m). }
 pose proof (obstruction (S k) d (S b) ltac:(lia) dv) as h.
 rewrite Nat.add_1_r, !du in h. rewrite p. nia.
Qed.

Lemma double n k : ways (S n) k<=2*ways n k.
Proof.
 destruct k as [|k];[cbn [ways];lia|].
 rewrite legal. pose proof (larger n k (S k) ltac:(lia)). lia.
Qed.

Lemma later n k t : ways (n+t) k<=power t*ways n k.
Proof.
 induction t as [|t ih].
 - rewrite Nat.add_0_r. change (ways n k<=1*ways n k). lia.
 - rewrite Nat.add_succ_r,du. pose proof (double (n+t) k). nia.
Qed.
Definition ref a := F.bin (3*a) a.
Lemma vertical n k : k<=n ->
    F.bin (S n) k*(S n-k)=S n*F.bin n k.
Proof.
 intro le. rewrite <- (reflect (S n) k ltac:(lia)).
 replace (S n-k) with (S (n-k)) by lia.
 rewrite Nat.mul_comm,F.count,reflect by auto. reflexivity.
Qed.

Lemma rightward a u : 5*u<=a -> 16^u*ref a<=11^u*F.bin (3*a+u) a.
Proof.
 induction u as [|u ih];intro l.
 - rewrite Nat.add_0_r. apply Nat.le_refl.
 - assert (step:16*F.bin (3*a+u) a<=11*F.bin (S (3*a+u)) a).
   { pose proof (vertical (3*a+u) a ltac:(lia)) as v.
     apply (proj2 (Nat.mul_le_mono_pos_r _ _ (S (3*a+u)-a) ltac:(lia))).
     rewrite <- (Nat.mul_assoc 11),v.
     assert (q:16*(S(3*a+u)-a)<=11*S(3*a+u)) by lia.
     pose proof (Nat.mul_le_mono_r _ _ (F.bin (3*a+u) a) q). nia. }
   specialize (ih ltac:(lia)).
   rewrite !Nat.pow_succ_r',Nat.add_succ_r.
   pose proof (Nat.mul_le_mono_l _ _ (11^u) step). nia.
Qed.

Lemma reference a d u k : a=S k -> 5*u<=a -> d<=a+u ->
   F.bin (3*a+u) a<=4*(power (a+u-d)*ways (2*a+d) k).
Proof.
 intros eq room le. pose proof (F.count (3*a+u-1) k) as h.
 replace (S k) with a in h by lia. replace (S (3*a+u-1)) with (3*a+u) in h by lia.
 assert (id:F.bin (3*a+u) a<=4*F.bin (3*a+u-1) k).
 { apply (proj2 (Nat.mul_le_mono_pos_l _ _ a ltac:(lia))). rewrite h.
   rewrite Nat.mul_assoc. apply Nat.mul_le_mono_r;lia. }
 eapply Nat.le_trans;[exact id|]. apply Nat.mul_le_mono_l.
 apply Nat.le_trans with (ways (2*a+d+(a+u-d)) k).
 - eapply Nat.le_trans;[apply to_count|apply grows;lia].
 - apply later.
Qed.

Lemma compare a d u k : a=S k -> 5*u<=a -> d<=a+u -> hit (2*a+d) k ->
   16^u*ref a<=16*a*11^u*power (a+u)*F.bin (2*a+u) (d/2).
Proof.
 intros eq hu hd hit0. eapply Nat.le_trans;[exact (rightward a u hu)|].
 eapply Nat.le_trans;[apply Nat.mul_le_mono_l;exact (reference a d u k eq hu hd)|].
 apply Nat.le_trans with (11^u*(4*(power (a+u-d)*(4*a*(power d*F.bin (2*a+u) (d/2)))))).
 - do 3 apply Nat.mul_le_mono_l.
   eapply Nat.le_trans;[exact (count_bound a d k eq hit0)|].
   apply Nat.mul_le_mono;[lia|]. apply Nat.mul_le_mono_l. apply grow_bin;lia.
 - assert (e:power (a+u)=power (a+u-d)*power d) by (rewrite <-pp;f_equal;lia).
   rewrite e. apply Nat.eq_le_incl. ring.
Qed.

Lemma tilt_one n t : t<=n -> 3^(n-t)*F.bin n t<=4^n.
Proof.
 revert t. induction n as [|n ih].
 - intros t h. replace t with 0 by lia. apply Nat.le_refl.
 - intros t h. destruct (Nat.eq_dec t (S n)) as [->|ne].
   + rewrite F.edge,Nat.sub_diag,Nat.pow_0_r,Nat.mul_1_r. apply Nat.neq_0_lt_0,Nat.pow_nonzero;lia.
   + rewrite Nat.pow_succ_r'.
     destruct t as [|t].
     * rewrite Nat.sub_0_r,Nat.pow_succ_r',F.left.
       specialize (ih 0 ltac:(lia)). rewrite Nat.sub_0_r,F.left in ih. nia.
     * rewrite F.next,Nat.sub_succ.
       pose proof (ih t ltac:(lia)) as a. pose proof (ih (S t) ltac:(lia)) as b.
       assert (q:3^(n-t)=3*3^(n-S t)) by
         (replace (n-t) with (S (n-S t)) by lia;rewrite Nat.pow_succ_r';auto).
       rewrite Nat.mul_add_distr_l. rewrite q at 2. nia.
Qed.

Lemma tilt a u t : 2*t<=a+u ->
  F.bin (2*a+u) t ^2 * 27^a * 3^u <= 256^a * 16^u.
Proof.
 intro h. set (n:=2*a+u). assert (l:t<=n) by (unfold n;lia).
 pose proof (Nat.pow_le_mono_l _ _ 2 (tilt_one n t l)) as sq.
 rewrite Nat.pow_mul_l,<- !Nat.pow_mul_r in sq.
 apply Nat.le_trans with (3^((n-t)*2)*F.bin n t^2).
 - replace (F.bin n t^2 * 27^a * 3^u) with (3^(3*a+u)*F.bin n t^2).
   + apply Nat.mul_le_mono_r,Nat.pow_le_mono_r;unfold n;lia.
   + rewrite Nat.pow_add_r,Nat.pow_mul_r. replace (3^3) with 27 by reflexivity. ring.
 - eapply Nat.le_trans;[exact sq|].
   replace (n*2) with (4*a+2*u) by (unfold n;lia).
   rewrite Nat.pow_add_r,!Nat.pow_mul_r. exact (Nat.le_refl _).
Qed.
