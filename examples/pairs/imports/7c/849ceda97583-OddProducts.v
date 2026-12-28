From Stdlib Require Import Reals Psatz ZArith PeanoNat Arith List.
Require Import OddArithmetic InverseOdd.
Open Scope R_scope.

Fixpoint run (N base n:nat) : R :=
 match n with
 | O => 1
 | S k => run N base k * (1-INR N/INR (base+S k))
 end.

Lemma join_run N base s r :
 run N base (s+r) = run N base s * run N (base+s) r.
Proof.
  induction r; [rewrite Nat.add_0_r; cbn [run]; ring|].
  rewrite Nat.add_succ_r. cbn [run]. rewrite IHr,Nat.add_succ_r,Nat.add_succ_r.
  rewrite Nat.add_assoc. ring.
Qed.

Definition slope t j a := U t/INR (power (S t)*a+j).
Lemma slope_in t j : (0<j<=power t)%nat -> smooth (slope t j).
Proof.
  intro size.
  assert (whole_:forall a, whole (slope t j a)).
  { intro a. apply limited; [lia|apply constrained;assumption]. }
  split;[assumption|].
  intros a b. exists ((0-1)*(slope t j a * slope t j b)).
  split;[apply prod_in;[apply minus_in;auto using zero_in,one_in|apply prod_in;auto]|].
  assert (na:INR (power (S t)*a+j)<>0) by (apply not_0_INR;lia).
  assert (nb:INR (power (S t)*b+j)<>0) by (apply not_0_INR;lia).
  unfold slope. rewrite !plus_INR,!mult_INR in na,nb. rewrite !plus_INR,!mult_INR.
  fold (U (S t)) in na,nb|-*. rewrite !twice in na,nb|-*.
  field;auto.
Qed.

Lemma local_run N u t n : Nat.divide (power u) N -> (t<=u)%nat -> (n<=power t)%nat ->
 exists f,smooth f /\ forall a,run N (power (S t)*a) n=1+U (u-t)*f a.
Proof.
  intros div order nle. induction n.
  - exists (fun _=>0). split; [apply smooth_const,zero_in|intros;cbn [run]; ring].
  - destruct (IHn ltac:(lia)) as [f [sf eq]].
    destruct (divide_u u u N (Nat.le_refl _) div) as [v [wv nv]].
    pose (g:= fun a=>v*slope t (S n) a).
    assert (sg:smooth g) by (apply smooth_scale;[assumption|apply slope_in;lia]).
    exists (fun a=>(f a-g a)-U (u-t)*f a*g a).
    split.
    + apply smooth_minus;[apply smooth_minus;assumption|].
      apply smooth_prod;[apply smooth_scale; auto using Uint|assumption].
    + intro a. cbn [run]. rewrite eq.
      assert (diff : INR N/INR (power (S t)*a+S n)=U (u-t)*g a).
      { unfold g,slope. rewrite nv.
        replace (U u) with (U (u-t)*U t) by (rewrite <-times;f_equal;lia).
        field. apply not_0_INR;lia. }
      rewrite diff;ring.
Qed.

Lemma ordinary N u n : Nat.divide (power u) N -> (n<power u)%nat -> one (run N 0 n).
Proof.
  intros div l. induction n; [apply odd_base|].
  cbn [run]. apply prod_one; [apply IHn;lia|].
  destruct u as [|u]; [cbv in l;lia|].
  assert (hi: ~ Nat.divide (power (S u)) (S n)).
  { intros f. pose proof (Nat.divide_pos_le _ _ (Nat.lt_0_succ _) f). lia. }
  pose proof (limited (S n) u (Nat.lt_0_succ _) hi) as w.
  destruct (divide_u (S u) (S u) N (Nat.le_refl _) div) as [v [a eq]].
  rewrite twice in eq.
  replace (INR N/INR (0+S n)) with (2*(v*(U u/INR (S n)))).
  - apply odd_sub;[apply odd_base|now apply prod_in].
  - rewrite eq,Nat.add_0_l. field;apply not_0_INR;lia.
Qed.

Definition wave N t a := sigma (power t) (fun j =>
  reci (power t*a+j)%nat * run N (power (S t)*a) (2*j)).
Lemma harmonic_split t a :
 harmonic (S t) a=harmonic t (2*a+0) + harmonic t (2*a+1).
Proof.
  unfold harmonic. remember (power (S t)) as y.
  set (h:=power t).
  assert (p:(y=h+h)%nat) by (subst y;rewrite du;unfold h;lia).
  replace y with (h+h)%nat at 1 by lia.
  rewrite split_sum. f_equal; apply sums;intros;f_equal;unfold h in *;nia.
Qed.

Lemma wave_split N t a :
 wave N (S t) a = wave N t (2*a+0)+run N (power (S (S t))*a) (power (S t))*wave N t (2*a+1).
Proof.
  unfold wave.
  replace (power (S t)) with (power t+power t)%nat at 1 by (rewrite du;lia).
  rewrite split_sum,<-distribute. f_equal.
  - apply sums;intros. rewrite !du. f_equal; f_equal;ring.
  - apply sums. intros j l.
    replace (power (S t)*a+(power t+j))%nat with (power t*(2*a+1)+j)%nat by (rewrite du;ring).
    replace (2*(power t+j))%nat with (power (S t)+2*j)%nat by (rewrite du;ring).
    rewrite join_run.
    replace (power (S (S t))*a+power (S t))%nat with (power (S t)*(2*a+1))%nat
      by (rewrite !du;ring). ring.
Qed.


(* Normalize by extracting a smooth multiple of the previous error. *)
Lemma correction N u t : Nat.divide (power u) N -> (t+3<=u)%nat ->
 exists f,smooth f /\
   forall a,wave N t a = harmonic t a + U (u+t-2)*f a.
Proof.
  intros enough high. induction t.
  - exists (fun _=>0). split; [apply smooth_const,zero_in|intro a].
    unfold wave,harmonic.
    change (0+reci (1*a+0)%nat*1 = (0+reci (1*a+0)%nat)+U (u+0-2)*0).
    ring.
  - destruct (IHt ltac:(lia)) as [f [sf err]].
    destruct (local_run N u (S t) (power (S t)) enough ltac:(lia) (Nat.le_refl _))
      as [q [sq full]].
    destruct (harmonic_normal t) as [g [sg [unit_ mean]]].
    pose (r:=fun a=>g a+U (u-t-2)*f a).
    assert (sr:smooth r) by (apply smooth_plus; [exact sg|apply smooth_scale;auto using Uint]).
    assert (comp:U (u+t-2)=U t*U t*U (u-t-2)).
    { rewrite <- !times. f_equal;lia. }
    assert (next:U (u+S t-2)=2*U (u+t-2)).
    { rewrite <-twice. f_equal;lia. }
    assert (cost: U (u-S t)*U t*U t = U (u+S t-2)).
    { rewrite <- !times. f_equal;lia. }
    exists (fun a=>(f (2*a+0)%nat+f (2*a+1)%nat)/2+q a*r (2*a+1)%nat).
    split; [apply smooth_plus;[apply average;assumption|apply smooth_prod;[assumption|apply smooth_down;assumption]]|].
    intro a. rewrite wave_split, harmonic_split, full.
    assert (we : forall x,wave N t x=U t*U t*r x).
    { intro x. rewrite err,mean,comp. unfold r;ring. }
    rewrite Rmult_plus_distr_r,Rmult_1_l.
    replace (U (u-S t)*q a*wave N t (2*a+1)) with (U (u+S t-2)*(q a*r (2*a+1)%nat))
     by (rewrite we,<-cost;ring).
    rewrite !err,next. field.
Qed.

Lemma normalize N u t : Nat.divide (power u) N -> (t+3<=u)%nat ->
 exists g,(forall a, one (g a)) /\ forall a,wave N t a=U t*U t*g a.
Proof.
  intros enough high.
  destruct (correction N u t enough high) as [f [[wf sf] e]].
  destruct (harmonic_normal t) as [g [_ [odd mean]]].
  exists (fun a=>g a+U (u-t-2)*f a). split;intro a.
  - destruct (even_u (u-t-2) ltac:(lia)) as [q [wq h]].
    rewrite h,Rmult_assoc. apply odd_add;auto using prod_in.
  - rewrite e,mean. replace (U (u+t-2)) with (U t*U t*U (u-t-2))
      by (rewrite <- !times;f_equal;lia). ring.
Qed.

Definition meter N n := sigma n (fun i=>reci i*run N 0 (2*i)).
Lemma intervals N t k :
 meter N (power t*k)=sigma k (fun a=>run N 0 (power (S t)*a)*wave N t a).
Proof.
  induction k; [unfold meter;rewrite Nat.mul_0_r;reflexivity|].
  rewrite Nat.mul_succ_r. unfold meter in *.
  rewrite split_sum,IHk. cbn [sigma]. f_equal.
  unfold wave. rewrite <-distribute. apply sums. intros j small.
  replace (2*(power t*k+j))%nat with (power (S t)*k+2*j)%nat by (rewrite du;ring).
  rewrite join_run,Nat.add_0_l. ring.
Qed.

Lemma odd_terms v (g:nat->R) :
 (forall a,(a<2*v+1)%nat->one (g a)) -> one (sigma (2*v+1) g).
Proof.
  induction v;intro all.
  - change (one (0+g O)). rewrite Rplus_0_l. apply all;lia.
  - specialize (IHv ltac:(intros a l;apply all;lia)).
    replace (2*S v+1)%nat with (S (S (2*v+1))) by lia.
    cbn [sigma]. set (a:=(2*v+1)%nat).
    destruct (all a ltac:(unfold a;lia)) as [r [ir e]].
    destruct (all (S a) ltac:(unfold a;lia)) as [s [is_ f]].
    rewrite e,f. replace (sigma a g + (1+2*r) + (1+2*s)) with (sigma a g+2*(1+r+s)) by ring.
    apply odd_add; [exact IHv|auto using plus_in,one_in].
Qed.

Lemma normal_meter N u t v : Nat.divide (power u) N -> (t+3<=u)%nat ->
 (2*(power t*(2*v+1))<=power u)%nat ->
 exists z,one z /\ meter N (power t*(2*v+1))=U t*U t*z.
Proof.
  intros enough high span. destruct (normalize N u t enough high) as [g [odd e]].
  exists (sigma (2*v+1) (fun a=>run N 0 (power (S t)*a)*g a)). split.
  - apply odd_terms. intros a small. apply prod_one;[|apply odd].
    apply (ordinary N u); [assumption|]. rewrite du. pose proof (p_pos t). nia.
  - rewrite intervals,<-distribute. apply sums. intros. rewrite e;ring.
Qed.
