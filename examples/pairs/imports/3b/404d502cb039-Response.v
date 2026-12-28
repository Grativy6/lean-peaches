From Stdlib Require Import Reals Psatz ZArith PeanoNat Arith List.
Require Import OddArithmetic InverseOdd OddProducts.
Open Scope R_scope.

Definition point (u x:nat) := (power u*x)%nat.
Definition rowProd u t n x a := run (point u x) (power (S t)*a) n.
Definition branch u t x a := wave (point u x) t a.
Definition base t x := branch (S t) t x 0.

Lemma factor u t j a x : (t<=u)%nat -> (0<j)%nat ->
 INR (point u x)/INR (power (S t)*a+j) = U (u-t)*INR x*slope t j a.
Proof.
  intros hi pos_. unfold point,slope. rewrite mult_INR. fold (U u).
  replace (U u) with (U (u-t)*U t) by (rewrite <-times;f_equal;lia).
  field;apply not_0_INR;lia.
Qed.

Lemma atZero u t n a : rowProd u t n 0 a=1.
Proof.
  induction n; [reflexivity|]. unfold rowProd in *. cbn [run]. rewrite IHn.
  unfold point. rewrite Nat.mul_0_r. change (1*(1-0/INR (power (S t)*a+S n))=1).
  field;apply not_0_INR;lia.
Qed.

Lemma start u t a : branch u t 0 a = harmonic t a.
Proof.
  unfold branch,wave,harmonic. apply sums. intros i l.
  fold (rowProd u t (2*i) 0 a). rewrite atZero. ring.
Qed.

Lemma extend u t n x a :
 rowProd u t (S n) x a = rowProd u t n x a *
 (1 - INR (point u x)/INR (power (S t)*a+S n)).
Proof. reflexivity. Qed.

Definition slopeP (u t n:nat) := exists f, smooth f /\
  forall x y,exists g,smooth g /\ forall a,
   rowProd u t n x a - rowProd u t n y a =
     U (u-t)*(INR x-INR y)*(f a+2*g a).

Lemma responds u t n : (S t<=u)%nat -> (n<=power t)%nat -> slopeP u t n.
Proof.
  intros high le. induction n.
  - exists (fun _=>0). split;[apply smooth_const,zero_in|].
    intros x y. exists (fun _=>0). split; [apply smooth_const,zero_in|].
    intro a. unfold rowProd. cbn [run]. ring.
  - destruct (IHn ltac:(lia)) as [f [sf response]].
    set (q:=slope t (S n)). assert (sq:smooth q) by (apply slope_in;lia).
    exists (fun a=>f a-q a). split;[now apply smooth_minus|]. intros x y.
    destruct (response x y) as [g [sg diff]].
    destruct (local_run (point u y) u t n (Nat.divide_factor_l _ _) ltac:(lia) ltac:(lia))
        as [h [sh value]].
    set (B:=U (u-t-1)).
    assert (scale:U (u-t)=2*B) by (unfold B;rewrite <-twice; f_equal;lia).
    exists (fun a=>g a - B*q a*(INR x*(f a+2*g a)+h a)).
    split.
    + apply smooth_minus; [assumption|]. apply smooth_prod.
      * apply smooth_scale;[apply Uint|assumption].
      * apply smooth_plus; [apply smooth_scale; [apply nat_in|]|exact sh].
        apply smooth_plus;[assumption|now apply smooth_scale;[exact two_in|]].
    + intro a. rewrite !extend,!factor by lia.
      specialize (diff a). specialize (value a).
      fold (rowProd u t n y a) in value. fold q.
      replace (rowProd u t n x a) with
        (rowProd u t n y a+U (u-t)*(INR x-INR y)*(f a+2*g a)) by lra.
      rewrite value,scale. ring.
Qed.

Definition related x y := exists w,(x+y=2*w)%nat.
Definition respondsAt u t := exists f,smooth f /\
 forall x y,(t+2<=u)%nat \/ related x y -> exists g,smooth g /\
 forall a,branch u t x a-branch u t y a =
           U (u+t-2)*(INR x-INR y)*(f a+2*g a).

Lemma allowance x y u t : (t+2<=u)%nat ->
 ((S t+2<=u)%nat \/ related x y) ->
 exists s,whole s /\ U (u-t-2)*(INR x+INR y)=2*s.
Proof.
  intros hi [extra|[w eq]].
  - destruct (even_u (u-t-2) ltac:(lia)) as [z [v e]].
    exists (z*(INR x+INR y)). split.
    + apply prod_in; auto using plus_in,nat_in.
    + rewrite e;ring.
  - exists (U (u-t-2)*INR w). split;[auto using prod_in,Uint,nat_in|].
    rewrite <-plus_INR,eq,mult_INR. change (U (u-t-2)*(2*INR w)=2*(U (u-t-2)*INR w)). ring.
Qed.


Definition residue s r x y q b v f h i g :=
 b*h + s*q*f + r*(y*(b*f+(q+2*b)*i) + x*(v*f+(q+2*v)*g)).
Lemma nice s r x y q b v f h i g :
 whole s -> whole r -> whole x -> whole y ->
 smooth q -> smooth b -> smooth v -> smooth f -> smooth h -> smooth i -> smooth g ->
 smooth (fun a=>residue s r x y (q a) (b a) (v a) (f a) (h a) (i a) (g a)).
Proof.
  intros. unfold residue.
  repeat first [assumption|apply smooth_const;[first [assumption|apply two_in]]
               |apply smooth_prod|apply smooth_plus].
Qed.

Lemma combine B r x y s q b v h i f0 f1 g0 g1 X Y p z a c :
 r*(x+y)=2*s ->
 X-Y=B*r*(x-y)*(f0+2*g0) ->
 p-z=B*r*(x-y)*(f1+2*g1) ->
 a-c=2*r*(x-y)*(q+2*b) ->
 a=1+2*r*x*(q+2*v) ->
 z=B*h+B*r*y*(f1+2*i) ->
 (X+a*p)-(Y+c*z)=
  2*(B*r)*(x-y)*((f0+f1)/2+q*h+2*((g0+g1)/2+residue s r x y q b v f1 h i g1)).
Proof.
  intros split left_ right_ diff start_ tail.
  replace s with (r*(x+y)/2) by lra.
  replace X with (Y+B*r*(x-y)*(f0+2*g0)) by lra.
  replace p with (z+B*r*(x-y)*(f1+2*g1)) by lra.
  replace c with (a-2*r*(x-y)*(q+2*b)) by lra.
  rewrite start_,tail. unfold residue. field.
Qed.

Lemma run_more u t x a :
 branch u (S t) x a = branch u t x (2*a+0) +
  rowProd u (S t) (power (S t)) x a * branch u t x (2*a+1).
Proof. apply wave_split. Qed.

Lemma wave_response u t : (S t<=u)%nat -> respondsAt u t.
Proof.
  intro high. induction t.
  - exists (fun _=>0). split; [apply smooth_const,zero_in|].
    intros x y _. exists (fun _=>0). split; [apply smooth_const,zero_in|].
    intro a. unfold branch,wave. change
      ((0+reci (1*a+0)%nat*1)-(0+reci (1*a+0)%nat*1)=U (u+0-2)*(INR x-INR y)*(0+2*0)).
    ring.
  - destruct (IHt ltac:(lia)) as [f [sf law]].
    destruct (responds u (S t) (power (S t)) high (Nat.le_refl _)) as [q [sq prod]].
    destruct (harmonic_normal t) as [h [sh [odd mean]]].
    exists (fun a=>(f (2*a+0)%nat+f (2*a+1)%nat)/2 + q a*h (2*a+1)%nat).
    split;[apply smooth_plus;[apply average;assumption|apply smooth_prod;[assumption|apply smooth_down;assumption]]|].
    intros x y par.
    assert (high2:(t+2<=u)%nat) by lia.
    destruct (law x y (or_introl high2)) as [g [sg diff]].
    destruct (law y O (or_introl high2)) as [i [si atY]].
    destruct (prod x y) as [b [sb D]].
    destruct (prod x O) as [v [sv E]].
    destruct (allowance x y u t ltac:(lia) par) as [s [whole_s relation]].
    set (r:=U (u-t-2)).
    exists (fun a=>(g (2*a+0)%nat+g (2*a+1)%nat)/2+
      residue s r (INR x) (INR y) (q a) (b a) (v a) (f (2*a+1)%nat)
             (h (2*a+1)%nat) (i (2*a+1)%nat) (g (2*a+1)%nat)).
    split.
    + apply smooth_plus;[apply average;assumption|].
      apply nice with (f:=fun a=>f (2*a+1)%nat) (h:=fun a=>h (2*a+1)%nat)
        (i:=fun a=>i (2*a+1)%nat) (g:=fun a=>g (2*a+1)%nat);
        first [assumption|apply Uint|apply nat_in|apply smooth_down;assumption].
    + intro a. set (B:=U t*U t).
      assert (old:U (u+t-2)=B*r) by (unfold B,r; rewrite <- !times;f_equal;lia).
      assert (new:U (u+S t-2)=2*(B*r)) by (rewrite <-old,<-twice;f_equal;lia).
      assert (scale:U (u-S t)=2*r) by (unfold r;rewrite <-twice;f_equal;lia).
      rewrite !run_more,new.
      apply combine; [exact relation|rewrite <-old;apply diff|rewrite <-old;apply diff|
        rewrite <-scale;apply D| |].
      * specialize (E a). rewrite atZero,scale in E.
        change (INR O) with 0 in E. nra.
      * specialize (atY (2*a+1)%nat). rewrite start,mean,old in atY.
        change (INR O) with 0 in atY. fold B in atY. nra.
Qed.
