(* A small integer norm proves linear independence in the real model. *)
From Stdlib Require Import Arith ZArith Lia Reals Psatz Ring.
Open Scope Z_scope.

Definition test (a b c d:Z) :=
   (a^2+5*b^2-2*c^2-10*d^2)^2 - 5*(2*a*b-4*c*d)^2.

Lemma five x y : (x^2-2*y^2)^2 mod 5=0 -> (5|x) /\ (5|y).
Proof.
  intro H. set (u:=x mod 5). set (v:=y mod 5).
  pose proof (Z.div_mod x 5 ltac:(lia)) as X. fold u in X.
  pose proof (Z.div_mod y 5 ltac:(lia)) as Y. fold v in Y.
  assert (U:0<=u<5) by (apply Z.mod_pos_bound;lia).
  assert (V:0<=v<5) by (apply Z.mod_pos_bound;lia).
  assert (P:(u^2-2*v^2)^2 mod 5=0).
  { set (a:=x/5). set (b:=y/5). fold a in X. fold b in Y.
    set (q:=5*a^2+2*a*u-2*(5*b^2+2*b*v)).
    assert (L:x^2-2*y^2=u^2-2*v^2+5*q) by (unfold q;rewrite X,Y;ring).
    rewrite L in H.
    replace ((u^2-2*v^2+5*q)^2) with
        ((u^2-2*v^2)^2+(2*q*(u^2-2*v^2)+5*q^2)*5) in H by ring.
    now rewrite Z.mod_add in H by lia. }
  assert (check:forall x, 0<=x<5 -> x=0 \/ x=1 \/ x=2 \/ x=3 \/ x=4) by lia.
  assert (J:u=0 /\ v=0).
  { clear - U V P check. destruct (check u U) as [->|[->|[->|[->| ->]]]],
       (check v V) as [->|[->|[->|[->| ->]]]];vm_compute in P;auto;discriminate. }
  split;rewrite <-Z.mod_divide by lia;tauto.
Qed.
Lemma down a b c d : test a b c d=0 -> (5|a) /\ (5|c).
Proof.
  intro E. apply five. apply Z.mod_divide;[lia|].
  exists ((2*a*b-4*c*d)^2-(b^2-2*d^2)*(2*(a^2-2*c^2)+5*(b^2-2*d^2))).
  unfold test in E.
  replace ((a^2-2*c^2)^2) with
   (((a^2+5*b^2-2*c^2-10*d^2)^2-5*(2*a*b-4*c*d)^2)+
    ((2*a*b-4*c*d)^2-(b^2-2*d^2)*(2*(a^2-2*c^2)+5*(b^2-2*d^2)))*5) by ring.
  rewrite E;ring.
Qed.
Lemma rotate a b c d : test (5*a) b (5*c) d=25*test b a d c.
Proof. unfold test;ring. Qed.
Lemma small n (a b c d:Z) :
   Z.abs a+Z.abs b+Z.abs c+Z.abs d<=Z.of_nat n ->
   test a b c d=0 -> a=0 /\ b=0 /\ c=0 /\ d=0.
Proof.
  revert a b c d. induction n as [|n I];intros a b c d L E;[lia|].
  destruct (down _ _ _ _ E) as [[x X] [z Z0]].
  rewrite (Z.mul_comm x 5) in X. rewrite (Z.mul_comm z 5) in Z0. subst a c.
  rewrite rotate in E. assert (Q:test b x d z=0) by lia.
  destruct (down _ _ _ _ Q) as [[y Y] [w W]].
  rewrite (Z.mul_comm y 5) in Y. rewrite (Z.mul_comm w 5) in W. subst b d.
  rewrite rotate in Q. destruct (Z.eq_dec (Z.abs x+Z.abs y+Z.abs z+Z.abs w) 0);[lia|].
  pose proof (I x y z w ltac:(lia) ltac:(lia)). lia.
Qed.
Lemma forced a b c d : test a b c d=0 -> a=0 /\ b=0 /\ c=0 /\ d=0.
Proof. apply (small (Z.to_nat (Z.abs a+Z.abs b+Z.abs c+Z.abs d)));lia. Qed.

Open Scope R_scope.
Definition v (a b c d:Z) :=
  IZR a+IZR b*sqrt 5+IZR c*sqrt 2+IZR d*sqrt 5*sqrt 2.
Lemma rad5 : sqrt 5^2=5.
Proof. rewrite <- (sqrt_def 5 ltac:(lra)) at 2. ring. Qed.
Lemma rad2 : sqrt 2^2=2.
Proof. rewrite <- (sqrt_def 2 ltac:(lra)) at 2. ring. Qed.

Lemma real_norm (a b c d:R) :
  a+b*sqrt 5+c*sqrt 2+d*sqrt 5*sqrt 2=0 ->
  (a^2+5*b^2-2*c^2-10*d^2)^2-5*(2*a*b-4*c*d)^2=0.
Proof.
  intro E. assert (X:a+b*sqrt 5= -((c+d*sqrt 5)*sqrt 2)) by nra.
  assert (Y:a^2+5*b^2-2*c^2-10*d^2= -(2*a*b-4*c*d)*sqrt 5).
  { pose proof (f_equal (fun x:R=>x^2) X) as T. cbn beta in T.
    replace ((- ((c+d*sqrt 5)*sqrt 2))^2) with ((c+d*sqrt 5)^2*(sqrt 2)^2) in T by ring. rewrite rad2 in T.
    replace ((a+b*sqrt 5)^2) with (a^2+2*a*b*sqrt 5+b^2*(sqrt 5)^2) in T by ring.
    replace ((c+d*sqrt 5)^2) with (c^2+2*c*d*sqrt 5+d^2*(sqrt 5)^2) in T by ring.
    rewrite rad5 in T. lra. }
  rewrite Y. replace ((- (2*a*b-4*c*d)*sqrt 5)^2) with ((2*a*b-4*c*d)^2*(sqrt 5)^2) by ring. rewrite rad5. ring.
Qed.
Lemma free a b c d : v a b c d=0 -> a=0%Z /\ b=0%Z /\ c=0%Z /\ d=0%Z.
Proof.
  intro H. apply forced,eq_IZR. unfold test.
  repeat first [rewrite plus_IZR|rewrite minus_IZR|rewrite mult_IZR|
     rewrite <- (pow_IZR _ 2)].
  apply real_norm;exact H.
Qed.
