(* Rational numbers with odd denominator, embedded in R for field arithmetic.
   This proof uses no p-adic completion. *)
From Stdlib Require Import Reals Psatz ZArith PeanoNat Arith List.
Open Scope R_scope.

Definition whole x := exists a b:Z, x*IZR (2*b+1)=IZR a.
Definition one x := exists z:R, whole z /\ x=1+2*z.
Definition power t := (2^t)%nat.
Definition U t := INR (power t).
Definition scaled u x := exists y,whole y /\ x=u*y.
Definition smooth (f:nat->R) := (forall i,whole (f i)) /\
 forall i j, scaled (2*(INR i-INR j)) (f i-f j).

Lemma iz z : whole (IZR z).
Proof. exists z,0%Z. rewrite Rmult_1_r. reflexivity. Qed.
Lemma nat_in n : whole (INR n).
Proof. rewrite INR_IZR_INZ. apply iz. Qed.

Lemma dual b d : ((2*b+1)*(2*d+1)=2*(b+d+2*b*d)+1)%Z.
Proof. ring. Qed.
Lemma plus_in x y : whole x -> whole y -> whole (x+y).
Proof.
  intros [a [b xb]] [c [d yd]].
  exists (a*(2*d+1)+c*(2*b+1))%Z,(b+d+2*b*d)%Z.
  rewrite <-dual,plus_IZR,(mult_IZR (2*b+1) (2*d+1)),(mult_IZR a),(mult_IZR c).
  rewrite <-xb,<-yd. ring.
Qed.
Lemma prod_in x y : whole x -> whole y -> whole (x*y).
Proof.
  intros [a [b xb]] [c [d yd]]. exists (a*c)%Z,(b+d+2*b*d)%Z.
  rewrite <-dual,(mult_IZR (2*b+1) (2*d+1)),(mult_IZR a),<-xb,<-yd. ring.
Qed.
Lemma minus_in x y : whole x -> whole y -> whole (x-y).
Proof.
  intros a [b [q e]]. apply plus_in;[assumption|].
  exists (-b)%Z,q. rewrite opp_IZR,<-e. ring.
Qed.
Lemma zero_in : whole 0.
Proof. exact (iz 0). Qed.
Lemma one_in : whole 1.
Proof. exact (iz 1). Qed.
Lemma two_in : whole 2.
Proof. exact (iz 2). Qed.
Lemma prod_one x y : one x -> one y -> one (x*y).
Proof.
  intros [v [a ->]] [w [b ->]]. exists (v+w+2*v*w). split;[|ring].
  repeat first [assumption|apply one_in|apply two_in|apply plus_in|apply prod_in].
Qed.
Lemma odd_add x y : one x -> whole y -> one (x+2*y).
Proof.
  intros [v [a ->]] b. exists (v+y). split; [now apply plus_in|ring].
Qed.
Lemma odd_sub x y : one x -> whole y -> one (x-2*y).
Proof.
  intros [v [a ->]] b. exists (v-y). split; [now apply minus_in|ring].
Qed.
Lemma odd_in x : one x -> whole x.
Proof.
  intros [v [a ->]]. apply plus_in;[apply one_in|now apply prod_in;[apply two_in|]].
Qed.
Lemma odd_base : one 1.
Proof. exists 0. split;[apply zero_in|ring]. Qed.
Lemma odd_inverse n : one (/INR (2*n+1)).
Proof.
  assert (eq: INR (2*n+1)=2*INR n+1) by (rewrite plus_INR,mult_INR;cbn;ring).
  assert (nz:INR (2*n+1)<>0) by (apply not_0_INR;lia).
  exists (-INR n/INR (2*n+1)). split.
  - exists (-Z.of_nat n)%Z,(Z.of_nat n).
    rewrite plus_IZR, mult_IZR,opp_IZR,<- INR_IZR_INZ.
    change (-INR n / INR (2*n+1)*(2*INR n+1) = -INR n).
    rewrite <-eq. field;assumption.
  - rewrite eq in *. field;assumption.
Qed.

Lemma p_pos t : (0<power t)%nat.
Proof. unfold power;pose proof (Nat.pow_nonzero 2 t ltac:(lia));lia. Qed.
Lemma du t : power (S t)=(2*power t)%nat.
Proof. reflexivity. Qed.
Lemma pp a b : power (a+b)=(power a*power b)%nat.
Proof. apply Nat.pow_add_r. Qed.
Lemma mono a b : (a<=b)%nat -> (power a<=power b)%nat.
Proof. unfold power;apply Nat.pow_le_mono_r;lia. Qed.
Lemma U0 : U 0=1.
Proof. reflexivity. Qed.
Lemma twice t : U (S t)=2*U t.
Proof. unfold U. rewrite du,mult_INR. reflexivity. Qed.
Lemma times a b : U (a+b)=U a*U b.
Proof. unfold U. rewrite pp,mult_INR. reflexivity. Qed.
Lemma Uint n : whole (U n).
Proof. apply nat_in. Qed.
Lemma pos n : 0<U n.
Proof. apply lt_0_INR, p_pos. Qed.
Lemma cancel u x y : 0<u -> u*x=u*y -> x=y.
Proof. intros p e. apply Rmult_eq_reg_l with u;[exact e|lra]. Qed.
Lemma count_zero t : scaled t 0.
Proof. exists 0;split;[apply zero_in|ring]. Qed.
Lemma scaled_sub t x y : scaled t x -> scaled t y -> scaled t (x-y).
Proof. intros [r [a ->]] [s [b ->]]. exists (r-s);split;[now apply minus_in|ring]. Qed.
Lemma scaled_add t x y : scaled t x -> scaled t y -> scaled t (x+y).
Proof. intros [r [a ->]] [s [b ->]]. exists (r+s);split;[now apply plus_in|ring]. Qed.
Lemma scaled_prod t x y : scaled t x -> whole y -> scaled t (x*y).
Proof. intros [r [a ->]] b. exists (r*y);split;[now apply prod_in|ring]. Qed.


Lemma scaled_one t : scaled t t.
Proof. exists 1. split;[exact one_in|ring]. Qed.
Lemma smooth_const y : whole y -> smooth (fun _=>y).
Proof.
  intro i. split; [auto|intros;replace (y-y) with 0 by ring;apply count_zero].
Qed.
Lemma smooth_plus f g : smooth f -> smooth g -> smooth (fun i=>f i+g i).
Proof.
  intros [af a] [bf b]. split;[intro;apply plus_in;auto|].
  intros i j. replace (f i+g i-(f j+g j)) with ((f i-f j)+(g i-g j)) by ring.
  apply scaled_add;auto.
Qed.
Lemma smooth_minus f g : smooth f -> smooth g -> smooth (fun i=>f i-g i).
Proof.
  intros [af a] [bf b]. split;[intro;apply minus_in;auto|].
  intros i j. replace (f i-g i-(f j-g j)) with ((f i-f j)-(g i-g j)) by ring.
  apply scaled_sub;auto.
Qed.
Lemma smooth_prod f g : smooth f -> smooth g -> smooth (fun i=>f i*g i).
Proof.
  intros [af a] [bf b]. split;[intro;apply prod_in;auto|].
  intros i j. replace (f i*g i-f j*g j) with ((f i-f j)*g i+(g i-g j)*f j) by ring.
  apply scaled_add;apply scaled_prod;auto.
Qed.
Lemma smooth_scale x f : whole x -> smooth f -> smooth (fun i=>x*f i).
Proof. intros p q. exact (smooth_prod _ _ (smooth_const _ p) q). Qed.

Lemma down f c : smooth f ->
  forall a b,scaled (4*(INR a-INR b)) (f (2*a+c)%nat-f (2*b+c)%nat).
Proof.
  intros [_ d] a b. specialize (d (2*a+c)%nat (2*b+c)%nat).
  replace (2*(INR (2*a+c)-INR (2*b+c))) with (4*(INR a-INR b)) in d; [exact d|].
  rewrite !plus_INR,!mult_INR. change (4*(INR a-INR b)=2*(2*INR a+INR c-(2*INR b+INR c))). ring.
Qed.
Lemma smooth_down f c : smooth f -> smooth (fun i=>f (2*i+c)%nat).
Proof.
  intro h. split;[intros;apply h|]. intros i j. destruct (down f c h i j) as [a [p e]].
  exists (2*a). split; [apply prod_in;auto using two_in|rewrite e;ring].
Qed.
Lemma average f : smooth f ->
  smooth (fun i=>(f (2*i+0)%nat+f (2*i+1)%nat)/2).
Proof.
  intro h. split.
  - intro i. destruct (proj2 h (2*i+1)%nat (2*i+0)%nat) as [a [p e]].
    rewrite plus_INR,plus_INR in e. change (f (2*i+1)%nat-f (2*i+0)%nat=2*(INR (2*i)+1-(INR (2*i)+0))*a) in e.
    replace ((f (2*i+0)%nat+f (2*i+1)%nat)/2) with (f (2*i+0)%nat+a) by lra.
    apply plus_in;[apply h|exact p].
  - intros i j. destruct (down f 0 h i j) as [a [p e]].
    destruct (down f 1 h i j) as [b [q d]].
    exists (a+b). split;[now apply plus_in|nra].
Qed.

Fixpoint sigma (n:nat) (f:nat->R) :=
 match n with O=>0 | S k=>sigma k f+f k end.
Lemma sums n f g :
 (forall k,(k<n)%nat -> f k=g k) -> sigma n f=sigma n g.
Proof.
  induction n;intro e;[reflexivity|]. cbn [sigma]. rewrite IHn,e;auto;intros;apply e;lia.
Qed.
Lemma split_sum x y f :
 sigma (x+y) f=sigma x f+sigma y (fun i=>f (x+i)%nat).
Proof.
  induction y;[rewrite Nat.add_0_r;cbn [sigma];ring|].
  rewrite Nat.add_succ_r. cbn [sigma]. rewrite IHy. ring.
Qed.
Lemma reverse_sum n f : sigma n f = sigma n (fun i=>f (n-1-i)%nat).
Proof.
  induction n;[reflexivity|]. change (sigma (S n) f = sigma (1+n) (fun i=>f (S n-1-i)%nat)).
  rewrite (split_sum 1 n (fun i=>f (S n-1-i)%nat)).
  cbn [sigma]. rewrite IHn.
  replace (S n-1-0)%nat with n by lia.
  rewrite Rplus_comm,Rplus_0_l. f_equal. apply sums. intros. f_equal. lia.
Qed.
Lemma distribute n c f :
 sigma n (fun i=>c*f i)=c*sigma n f.
Proof. induction n;cbn [sigma];[ring|rewrite IHn;ring]. Qed.
Lemma total_plus n f g :
 sigma n (fun i=>f i+g i)=sigma n f+sigma n g.
Proof. induction n;cbn [sigma];[ring|rewrite IHn;ring]. Qed.
Lemma total_sub n f g :
 sigma n (fun i=>f i-g i)=sigma n f-sigma n g.
Proof. induction n;cbn [sigma];[ring|rewrite IHn;ring]. Qed.
Lemma whole_sum n f : (forall i,(i<n)%nat->whole (f i)) -> whole (sigma n f).
Proof.
  induction n;intro p;cbn [sigma];[apply zero_in|].
  apply plus_in; [apply IHn;intros|];apply p;lia.
Qed.
Lemma scale_sum n v f :
 (forall i,(i<n)%nat->scaled v (f i)) -> scaled v (sigma n f).
Proof.
  induction n;intro p;cbn [sigma];[apply count_zero|].
  apply scaled_add;[apply IHn;intros|]; apply p; lia.
Qed.


Lemma exact_odd x : one x -> ~scaled 2 x.
Proof.
  intros [a [ia e]] [b [ib f]].
  destruct (minus_in _ _ ib ia) as [k [m h]].
  assert (p : IZR (2*m+1)=IZR (2*k)).
  { rewrite mult_IZR, <- h. change (IZR (2*m+1)=2*((b-a)*IZR (2*m+1))). nra. }
  apply eq_IZR in p. lia.
Qed.
Lemma double_power z n y : one y -> U z=U n*y -> (z<=n)%nat.
Proof.
  intros odd e. destruct (Nat.le_gt_cases z n);[assumption|].
  exfalso. apply (exact_odd _ odd).
  exists (U (z-S n)). split;[apply Uint|]. apply (cancel _ _ _ (pos n)).
  rewrite <-e. replace (U n*(2*U (z-S n))) with (U (S n) * U (z-S n)) by (rewrite twice;ring).
  rewrite <-times. f_equal; lia.
Qed.

Lemma parity n : exists m,(n=2*m \/ n=2*m+1)%nat.
Proof.
  exists (n/2)%nat. pose proof (Nat.div_mod n 2 ltac:(lia)).
  pose proof (Nat.mod_upper_bound n 2 ltac:(lia)). lia.
Qed.

Lemma twos n : (0<n)%nat -> exists t r,(n=power t*(2*r+1))%nat.
Proof.
  induction n using lt_wf_ind. intro p. destruct (parity n) as [m [e|e]].
  - destruct (H m ltac:(lia) ltac:(lia)) as [t [r d]].
    exists (S t),r. rewrite du. nia.
  - exists O,m. unfold power;cbn;lia.
Qed.

Lemma excluded i t : (0<i<=power t)%nat -> ~Nat.divide (power (S t)) i.
Proof.
  intros hi [v eq]. rewrite du in eq. destruct v;nia.
Qed.
Lemma constrained t a v : (0<v<=power t)%nat -> ~Nat.divide (power (S t)) (power (S t)*a+v).
Proof.
  intros size d. apply (excluded _ _ size).
  apply (Nat.divide_add_cancel_r _ _ _ (Nat.divide_factor_l _ _) d).
Qed.
Lemma limited i t : (0<i)%nat -> ~Nat.divide (power (S t)) i -> whole (U t / INR i).
Proof.
  intros posI miss. destruct (twos i posI) as [v [r e]].
  assert (hi:(v<=t)%nat).
  { destruct (Nat.le_gt_cases v t) as [h|big];[assumption|]. exfalso. apply miss.
    exists (power (v-S t)*(2*r+1))%nat.
    replace v with (S t+(v-S t))%nat in e by lia. rewrite pp in e. nia. }
  rewrite e,mult_INR. fold (U v).
  replace (U t) with (U v*U (t-v)) by (rewrite <-times;f_equal;lia).
  replace (U v*U (t-v)/(U v*INR (2*r+1))) with (U (t-v) * /INR (2*r+1)).
  - apply prod_in; [apply Uint|apply odd_in,odd_inverse].
  - field. split; [apply not_0_INR;lia|pose proof (pos v);lra].
Qed.

Lemma big_dvd a b : (a<=b)%nat -> Nat.divide (power a) (power b).
Proof.
  intro le. exists (power (b-a)). rewrite <-pp. f_equal;lia.
Qed.
Lemma u_scale a b : (a<=b)%nat -> scaled (U a) (U b).
Proof.
  intro le. exists (U (b-a)). split; [apply Uint|rewrite <-times;f_equal;lia].
Qed.
Lemma even_u a : (0<a)%nat -> scaled 2 (U a).
Proof. intros; change (scaled (U 1) (U a)). now apply u_scale. Qed.
Lemma divide_u a b v : (a<=b)%nat -> Nat.divide (power b) v -> scaled (U a) (INR v).
Proof.
  intros le dv. destruct (Nat.divide_trans _ _ _ (big_dvd _ _ le) dv) as [r e].
  exists (INR r). split;[apply nat_in|rewrite e,mult_INR; unfold U; ring].
Qed.
