From Stdlib Require Import Reals Psatz ZArith PeanoNat Arith List.
Require Import OddArithmetic.
Open Scope R_scope.

Definition ODD (a:nat) := 2*INR a+1.
Definition reci (a:nat) := /ODD a.
Lemma unit_o a : one (ODD a).
Proof. exists (INR a);split; [apply nat_in|unfold ODD;ring]. Qed.
Lemma nz a : ODD a<>0.
Proof. unfold ODD. pose proof (pos_INR a);lra. Qed.
Lemma unit_r a : one (reci a).
Proof.
  unfold reci. replace (ODD a) with (INR (2*a+1)) by
    (unfold ODD;rewrite plus_INR,mult_INR;cbn;ring). apply odd_inverse.
Qed.
Lemma integral_r a : whole (reci a).
Proof. apply odd_in,unit_r. Qed.
Lemma inverse a : ODD a*reci a=1.
Proof. unfold reci. field;apply nz. Qed.
Lemma diff u v : reci u - reci v = (ODD v-ODD u)*(reci u*reci v).
Proof. unfold reci. field;auto using nz. Qed.

Lemma average_odd t f : one (f O) ->
  (forall i j, (i<power t)%nat -> (j<power t)%nat ->
    scaled (4*(INR i-INR j)) (f i-f j)) ->
  one (sigma (power t) f / U t).
Proof.
  intros root. induction t; intro regular.
  - change (one ((0+f O)/1)). replace ((0+f O)/1) with (f O) by field. assumption.
  - pose proof (p_pos t). rewrite du in regular.
    specialize (IHt ltac:(intros;apply regular;lia)).
    assert (gap : scaled (4*U t) (sigma (power t) (fun i=> f (power t+i)%nat)-sigma (power t) f)).
    { rewrite <-total_sub. apply scale_sum. intros i l.
      pose proof (regular (power t+i)%nat i ltac:(lia) ltac:(lia)) as bound.
      rewrite plus_INR in bound. replace (INR (power t)+INR i-INR i) with (U t) in bound
        by (unfold U;ring). exact bound. }
    destruct gap as [r [odd eq]].
    replace (power (S t)) with (power t+power t)%nat by (rewrite du;lia).
    rewrite split_sum,twice. pose proof (pos t).
    replace (sigma (power t) (fun i=> f (power t+i)%nat)) with
      (sigma (power t) f+4*U t*r) by lra.
    replace ((sigma (power t) f+(sigma (power t) f+4*U t*r))/(2*U t))
      with (sigma (power t) f / U t +2*r) by (field;lra).
    now apply odd_add.
Qed.

Definition lower t a i := (power (S t)*a+i)%nat.
Definition upper t a i := (power (S t)*a+(power (S t)-1-i))%nat.
Definition pair t a i := reci (lower t a i) * reci (upper t a i).
Definition harmonic t a := sigma (power t) (fun i=>reci (power t*a+i)%nat).
Definition group t a := sigma (power t) (pair t a) / U t.

Lemma pair_one t a j : one (pair t a j).
Proof. apply prod_one;apply unit_r. Qed.

Lemma pair_sum t a i : (i<power t)%nat ->
 ODD (lower t a i)+ODD (upper t a i)=4*U t*ODD a.
Proof.
  intro l.
  assert (L : (lower t a i + upper t a i+1=power (S t)*(2*a+1))%nat).
  { unfold lower,upper. rewrite du. nia. }
  apply (f_equal INR) in L.
  rewrite !plus_INR,mult_INR,plus_INR,mult_INR in L.
  fold (U (S t)) in L. rewrite twice in L. unfold ODD.
  change (INR (lower t a i)+INR (upper t a i)+1=2*U t*(2*INR a+1)) in L.
  lra.
Qed.

Lemma within t a i j : (i<power t)%nat -> (j<power t)%nat ->
 scaled (4*(INR i-INR j)) (pair t a i - pair t a j).
Proof.
  intros l r. pose proof (pair_sum t a i l) as p.
  pose proof (pair_sum t a j r) as q.
  set (u:=lower t a i) in *. set (v:=upper t a i) in *.
  set (x:=lower t a j) in *. set (y:=upper t a j) in *.
  assert (e : ODD u-ODD x=2*(INR i-INR j)).
  { unfold ODD,u,x,lower. rewrite !plus_INR;ring. }
  assert (g : ODD x*ODD y - ODD u*ODD v=4*(INR i-INR j)*(INR u-INR y)).
  { replace (4*(INR i-INR j)*(INR u-INR y)) with ((ODD u-ODD x)*(ODD u-ODD y)).
    - replace (ODD v) with (ODD x+ODD y-ODD u) by lra. ring.
    - rewrite e. unfold ODD;ring. }
  exists ((INR u-INR y)* (pair t a i * pair t a j)).
  split.
  - apply prod_in;[apply minus_in;apply nat_in|apply prod_in;apply odd_in,pair_one].
  - unfold pair. fold u v x y. rewrite <- Rmult_assoc, <-g.
    unfold reci. field;repeat split; apply nz.
Qed.


Lemma group_unit t a : one (group t a).
Proof. apply average_odd;[apply pair_one|apply within]. Qed.
Lemma across t a b c :
 scaled (4*U t*(INR a-INR b))
 (reci (power (S t)*a+c)%nat - reci (power (S t)*b+c)%nat).
Proof.
  rewrite diff. exists ((0-1)*(reci (power (S t)*a+c)%nat*reci (power (S t)*b+c)%nat)).
  split.
  - apply prod_in;[apply minus_in;auto using one_in,zero_in|apply prod_in;apply integral_r].
  - unfold ODD. rewrite !plus_INR,!mult_INR. fold (U (S t)). rewrite twice;ring.
Qed.
Lemma group_smooth t : smooth (group t).
Proof.
  split; [intro;apply odd_in,group_unit|].
  intros a b.
  assert (e : scaled (4*U t*(INR a-INR b))
     (sigma (power t) (pair t a)-sigma (power t) (pair t b))).
  { rewrite <-total_sub. apply scale_sum. intros j _.
    unfold pair. replace (reci (lower t a j)*reci (upper t a j)-
      reci (lower t b j)*reci (upper t b j))
      with ((reci (lower t a j)-reci (lower t b j))*reci (upper t a j)
       +(reci (upper t a j)-reci (upper t b j))*reci (lower t b j)) by ring.
    apply scaled_add;apply scaled_prod;try apply integral_r;apply across. }
  destruct e as [q [v e]]. exists (2*q). split;[auto using prod_in,two_in|].
  unfold group. rewrite <-Rdiv_minus_distr, e. field. pose proof (pos t);lra.
Qed.

Lemma smooth_odd : smooth ODD.
Proof.
  split; [intro;apply odd_in,unit_o|].
  intros i j. exists 1. split;[apply one_in|unfold ODD;ring].
Qed.

Lemma harmonic_normal t : exists f, smooth f /\ (forall a, one (f a)) /\
 forall a,harmonic t a=U t*U t*f a.
Proof.
  destruct t.
  - exists reci. split.
    + split;[apply integral_r|]. intros i j. rewrite diff.
      exists ((0-1)*(reci i * reci j)).
      split; [apply prod_in;[apply minus_in;auto using zero_in,one_in|apply prod_in;apply integral_r]|unfold ODD;ring].
    + split; [apply unit_r|]. intro a. unfold harmonic. rewrite U0.
      change (0+reci (1*a+0)%nat=1*1*reci a).
      rewrite Nat.mul_1_l,Nat.add_0_r. ring.
  - exists (fun a=>ODD a*group t a). split; [apply smooth_prod;auto using smooth_odd,group_smooth|].
    split;[intro;apply prod_one;auto using unit_o,group_unit|].
    intro a. unfold harmonic. set (h:=power t).
    change (sigma (power (S t)) (fun i=>reci (lower t a i))=U (S t)*U (S t)*(ODD a*group t a)).
    replace (power (S t)) with (h+h)%nat by (unfold h;rewrite du;lia).
    rewrite split_sum. rewrite (reverse_sum h (fun i=>reci (lower t a (h+i)%nat))).
    rewrite <-total_plus.
    assert (step:forall i,(i<h)%nat ->
      reci (lower t a i)+reci (lower t a (h+(h-1-i))%nat)=4*U t*ODD a*pair t a i).
    { intros i l.
      replace (lower t a (h+(h-1-i))%nat) with (upper t a i)
        by (unfold lower,upper,h in *;rewrite du;lia).
      rewrite <-(pair_sum t a i l). unfold pair,reci. field; auto using nz. }
    rewrite (sums h _ _ step),distribute. unfold group,h.
    rewrite twice. field. pose proof (pos t);lra.
Qed.
