From Stdlib Require Import Arith PeanoNat Lia.
Require Import OddArithmetic RowScale ShortPrice.
Open Scope nat_scope.

Lemma reflect n i : i<=n -> F.bin n (n-i)=F.bin n i.
Proof.
 intro h. pose proof (symmetry i (n-i)) as a.
 replace (i+(n-i)) with n in a by lia. symmetry;assumption.
Qed.
Lemma chain n j i : i<=j -> j<=n ->
    F.bin n j*F.bin j i=F.bin n i*F.bin (n-i) (j-i).
Proof.
 intros a b. pose proof (subsets i (j-i) (n-j)) as e.
 replace (i+(j-i)) with j in e by lia. replace (j+(n-j)) with n in e by lia.
 replace (j-i+(n-j)) with (n-i) in e by lia. rewrite reflect in e by lia. exact e.
Qed.

Lemma grow_bin n m i : n<=m -> F.bin n i <= F.bin m i.
Proof.
 intro h. induction h as [|m h a];[lia|].
 destruct i as [|i]; [rewrite !F.left;lia|].
 rewrite F.next. lia.
Qed.
Lemma to_count n i : F.bin n i<=ways n i.
Proof. destruct i;[rewrite F.left|];cbn [ways];lia. Qed.

Lemma remove_odd n a e t : 0<a<=n -> 0<t ->
    Nat.divide (power e) (F.bin n a*t) -> power e<=n*t.
Proof.
 intros good pos div. destruct (Nat.log2_spec n ltac:(lia)) as [l h].
 destruct (odd_cover _ _ h) as [r odd].
 assert (b:Nat.divide (F.bin n a) (common n)).
 { eapply Nat.divide_trans;[apply Nat.divide_factor_r|apply clears_bin;assumption]. }
 assert (d:Nat.divide (power e) ((2*r+1)*(power (Nat.log2 n)*t))).
 { replace ((2*r+1)*(power (Nat.log2 n)*t)) with (power (Nat.log2 n)*(2*r+1)*t) by ring.
   apply (Nat.divide_trans _ _ _ div). apply Nat.mul_divide_mono_r.
   exact (Nat.divide_trans _ _ _ b odd). }
 apply Nat.gauss in d; [|rewrite Nat.gcd_comm;apply odd_coprime].
 apply Nat.le_trans with (power (Nat.log2 n)*t);
 [apply Nat.divide_pos_le;[apply Nat.mul_pos_pos;auto using p_pos|exact d]|].
 exact (Nat.mul_le_mono_r _ _ _ l).
Qed.

Lemma adjacent_bound t h : h<t -> F.bin (S t) (S h)<=power t.
Proof.
 intro a. pose proof (larger t (S h) t a) as v.
 rewrite all in v. change (ways t h+F.bin t (S h)<=power t) in v.
 rewrite F.next. pose proof (to_count t h). lia.
Qed.
Lemma common_row t : exists B, 0<B /\ (forall i,i<=t -> Nat.divide (F.bin t i) B) /\
    (t+1)*B<=power (2*t).
Proof.
 induction t as [t ih] using lt_wf_ind. destruct (Nat.eq_dec t 0) as [->|ne].
 - exists 1. split;[lia|]. split.
   + intros i l. replace i with 0 by lia. rewrite F.left. apply Nat.divide_refl.
   + apply Nat.le_refl.
 - pose proof (Nat.div_mod t 2 ltac:(lia)). pose proof (Nat.mod_upper_bound t 2 ltac:(lia)).
   set (h:=t/2) in *. assert (lt:h<t) by lia.
   destruct (ih h lt) as [b [pos [hits bound]]].
   assert (early:forall i,i<=h -> Nat.divide (F.bin t i) (F.bin t h*b)).
   { intros i lo. destruct (hits i lo) as [q eq].
     replace (F.bin t h*b) with ((F.bin t h*F.bin h i)*q) by (rewrite eq;ring).
     rewrite chain by lia. apply Nat.divide_mul_l. apply Nat.divide_factor_l. }
   exists (F.bin t h*b). split;[apply Nat.mul_pos_pos;[apply above;lia|assumption]|].
   split.
   + intros i hi. destruct (le_dec i h);[apply early;lia|].
     rewrite <- (reflect _ _ hi). apply early;lia.
   + replace ((t+1)*(F.bin t h*b)) with (F.bin (S t) (S h)*((h+1)*b)).
     * eapply Nat.le_trans; [exact (Nat.mul_le_mono _ _ _ _ (adjacent_bound t h lt) bound)|].
       rewrite <-pp. apply mono;lia.
     * pose proof (F.count t h). nia.
Qed.

Lemma exchange a d t i : i<=t -> 2*t<=d ->
    F.bin (2*a+d) (a+i) * F.bin (a+t) t * F.bin t i =
    F.bin (2*a+d) a * F.bin (a+d) i * F.bin (a+t) (t-i).
Proof.
 intros le half.
 pose proof (chain (2*a+d) (a+i) a ltac:(lia) ltac:(lia)) as u.
 replace (2*a+d-a) with (a+d) in u by lia. replace (a+i-a) with i in u by lia.
 pose proof (chain (a+t) t (t-i) ltac:(lia) ltac:(lia)) as v.
 replace (a+t-(t-i)) with (a+i) in v by lia. replace (t-(t-i)) with i in v by lia.
 rewrite (reflect t i le), <- (symmetry a i) in v.
 rewrite <-Nat.mul_assoc,v,<-u. ring.
Qed.

Lemma comparison a d t i : i<=t -> 2*t<=d ->
    F.bin (a+d) i*F.bin (a+t) (t-i) <= F.bin (a+d) t*F.bin t i.
Proof.
 intros le half. rewrite (chain (a+d) t i le ltac:(lia)).
 apply Nat.mul_le_mono_l. apply grow_bin;lia.
Qed.
