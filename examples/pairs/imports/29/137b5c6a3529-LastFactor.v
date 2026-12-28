(* Why only 2 and 3 can force the last comparison once k is at least 4. *)
From Stdlib Require Import Arith PeanoNat ZArith Lia List Bool.
Require Import Columns PrimeLoad TurnLength.
Import ListNotations.

Definition once p m := Nat.divide p m /\ ~Nat.divide (p*p) m.
Definition special m := once 2 m \/ once 3 m.
Definition sharp m k := exists n d,window m k d n (k-1) /\ ~tail m k d n.
Definition r n k := Z.of_nat (Sums n k).
Lemma advance n k : r (S n) (S k)=(r n k+r n (S k))%Z.
Proof. unfold r,Sums. rewrite RowScale.legal,Nat2Z.inj_add. reflexivity. Qed.
Lemma count1 n : r n 1=(Z.of_nat n+1)%Z.
Proof. unfold r. rewrite slope1;lia. Qed.

Local Open Scope Z_scope.
Definition P2 x := x*x+x+2.
Definition P3 x := x^3+5*x+6.
Definition P4 x := x^4-2*x^3+11*x^2+14*x+24.

Lemma count2 n : 2*r n 2=P2 (Z.of_nat n).
Proof.
  induction n;[reflexivity|].
  rewrite advance,Z.mul_add_distr_l,IHn,count1,Nat2Z.inj_succ.
  unfold P2;ring.
Qed.
Lemma count3 n : 6*r n 3=P3 (Z.of_nat n).
Proof.
  induction n;[reflexivity|]. rewrite advance,Z.mul_add_distr_l,IHn,Nat2Z.inj_succ.
  replace (6*r n 2) with (3*P2 (Z.of_nat n)) by (rewrite <-count2;ring).
  unfold P3,P2;ring.
Qed.
Lemma count4 n : 24*r n 4=P4 (Z.of_nat n).
Proof.
  induction n;[reflexivity|]. rewrite advance,Z.mul_add_distr_l,IHn,Nat2Z.inj_succ.
  replace (24*r n 3) with (4*P3 (Z.of_nat n)) by (rewrite <-count3;ring).
  unfold P4,P3;ring.
Qed.

(* These two combinations never divide by a factorial. *)
Lemma combine x d :
 let a:=P2 (x+d)-P2 x in
 let b:=P3 (x+d)-P3 x in
 let c:=P4 (x+d)-P4 x in
 c+4*b-(2*x*x+2*x*d+d*d+2*x+d+10)*a=24*d /\
 4*b-3*(2*x+d-1)*a=(d*d+23)*d.
Proof. unfold P2,P3,P4;split;ring. Qed.

Lemma combine_at n d :
 let a:=2*diff 2 d n in
 let b:=6*diff 3 d n in
 let c:=24*diff 4 d n in
 let x:=Z.of_nat n in let y:=Z.of_nat d in
 c+4*b-(2*x*x+2*x*y+y*y+2*x+y+10)*a=24*y /\
 4*b-3*(2*x+y-1)*a=(y*y+23)*y.
Proof.
  pose proof (combine (Z.of_nat n) (Z.of_nat d)) as H.
  cbn zeta in H |- *. rewrite <- Nat2Z.inj_add, <- !count2, <- !count3, <- !count4 in H.
  rewrite <- !Z.mul_sub_distr_l in H. exact H.
Qed.

Lemma bill m n d (A:agrees m 2 d n) (B:agrees m 3 d n) (C:agrees m 4 d n) :
  Nat.divide m (24*d) /\ Nat.divide m ((d*d+23)*d).
Proof.
  unfold agrees in *. destruct (combine_at n d) as [E F]. cbn zeta in *.
  rewrite !cast_div,!Nat2Z.inj_mul,!Nat2Z.inj_add,!Nat2Z.inj_mul.
  change (Z.of_nat 0) with 0. change (Z.of_nat 24) with 24.
  change (Z.of_nat 23) with 23. rewrite !Z.sub_0_r,<-E,<-F.
  split;apply Z.divide_sub_r;repeat first [assumption|apply Z.divide_add_r|apply Z.divide_mul_r].
Qed.
Local Close Scope Z_scope.

Definition test4 x y :=
  forallb (fun i=>Nat.eqb (Sums x i mod 4) (Sums y i mod 4)) [2;3;4].
Lemma grid : forallb (fun x=>forallb (fun y=>
    negb (test4 x y) || Nat.eqb (x mod 2) (y mod 2)) (seq 0 16)) (seq 0 16)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma shifted m k q (G:Nat.divide (period m k) q) x :
  Sums (x+q) k mod m=Sums x k mod m.
Proof. apply modulo. exact (proj2 (tail_test m k q 0) G x ltac:(lia)). Qed.

Lemma reduce m k q x (G:Nat.divide (period m k) q) :
  Sums x k mod m=Sums (x mod q) k mod m.
Proof.
  destruct (Nat.eq_dec q 0) as [->|J];[reflexivity|].
  pose proof (Nat.div_mod x q J) as Q.
  assert (D:Nat.divide (period m k) (q*(x/q))) by now apply Nat.divide_mul_l.
  rewrite <- (shifted m k _ D (x mod q)). f_equal. f_equal;lia.
Qed.

Lemma constant4 k : 2<=k<=4 -> Nat.divide (period 4 k) 16.
Proof.
  intro I. rewrite <-Nat.Lcm0.mod_divide.
  assert (k=2 \/ k=3 \/ k=4) by lia.
  destruct H as [->|[->| ->]];vm_compute;reflexivity.
Qed.
Lemma even m d n (G:Nat.divide 4 m) (A:agrees m 2 d n)
    (B:agrees m 3 d n) (C:agrees m 4 d n) : Nat.divide 2 d.
Proof.
  assert (T:test4 (n mod 16) ((n+d) mod 16)=true).
  { unfold test4. apply forallb_forall. intros i J.
    assert (I:i=2 \/ i=3 \/ i=4) by (cbn [In] in J;intuition).
    assert (H:agrees m i d n) by (destruct I as [->|[->| ->]];assumption).
    pose proof (constant4 i ltac:(lia)) as D.
    apply Nat.eqb_eq. rewrite <- (reduce 4 i 16 n D),<-(reduce 4 i 16 (n+d) D).
    symmetry. apply modulo. unfold agrees in H. eapply Z.divide_trans;[|exact H].
    destruct G as [v V]. rewrite V,Nat2Z.inj_mul. exists (Z.of_nat v);reflexivity. }
  pose proof grid as H. rewrite forallb_forall in H.
  specialize (H (n mod 16) ltac:(apply in_seq;pose proof (Nat.mod_upper_bound n 16 ltac:(lia));lia)).
  rewrite forallb_forall in H.
  specialize (H ((n+d) mod 16) ltac:(apply in_seq;pose proof (Nat.mod_upper_bound (n+d) 16 ltac:(lia));lia)).
  rewrite T in H. cbn [negb orb] in H. apply Nat.eqb_eq in H.
  pose proof (Nat.div_mod n 16 ltac:(lia)).
  pose proof (Nat.div_mod (n+d) 16 ltac:(lia)).
  pose proof (Nat.div_mod (n mod 16) 2 ltac:(lia)).
  pose proof (Nat.div_mod ((n+d) mod 16) 2 ltac:(lia)).
  exists ((8*((n+d)/16)+((n+d) mod 16)/2)-(8*(n/16)+(n mod 16)/2)). lia.
Qed.

Lemma price24 p (P:D.prime p) (L:Nat.divide p 24) : p=2 \/ p=3.
Proof.
  change (Nat.divide p (2^3*3)) in L.
  pose proof (proj1 P) as B.
  destruct (D.splitPrime _ _ _ P L) as [V|V].
  - destruct (proj2 D.prime2 p (D.primePower _ _ _ P V));lia.
  - destruct (proj2 D.prime3 p V);lia.
Qed.

Lemma exact_factor m k d n (M:0<m) (K:4<=k) (W:window m k d n (k-1))
   (T:~tail m k d n) : special m.
Proof.
  pose proof (last_columns _ _ _ _ W) as A.
  destruct (bill m n d (A 2 ltac:(lia)) (A 3 ltac:(lia)) (A 4 ltac:(lia))) as [D24 D23].
  set (g:=Nat.gcd 24 (d*d+23)).
  assert (B:Nat.divide m (g*d)) by
    (unfold g;rewrite <-Nat.gcd_mul_mono_r;now apply Nat.gcd_greatest).
  assert (E:1<Nat.gcd m g).
  { pose proof (nonzero _ _ M (Nat.gcd_divide_l m g)).
    destruct (Nat.eq_dec (Nat.gcd m g) 1);[exfalso|lia].
    apply T. apply (last_test m k d n ltac:(lia) W).
    now apply (Nat.gauss m g). }
  destruct (D.prime_factor _ E) as (p&P&F).
  pose proof (Nat.divide_trans _ _ _ F (Nat.gcd_divide_l m g)) as U.
  pose proof (Nat.divide_trans _ _ _ F (Nat.gcd_divide_r m g)) as V.
  pose proof (Nat.divide_trans _ _ _ V (Nat.gcd_divide_l _ _)) as P24.
  pose proof (Nat.divide_trans _ _ _ V (Nat.gcd_divide_r _ _)) as P23.
  assert (N:~Nat.divide p d).
  { intro div. assert (R:Nat.divide p (d*d)) by now apply Nat.divide_mul_l.
    pose proof (Nat.divide_add_cancel_r _ _ _ R P23) as Z.
    destruct (price24 p P P24) as [->| ->];rewrite <-Nat.Lcm0.mod_divide in Z;discriminate. }
  destruct (price24 p P P24) as [->| ->].
  - left. split;[exact U|]. intro Y. exact (N (even m d n Y (A 2 ltac:(lia))
      (A 3 ltac:(lia)) (A 4 ltac:(lia)))).
  - right. split;[exact U|]. intro Y. apply N.
    destruct (Nat.divide_trans _ _ _ Y D24) as [q H].
    exists (3*d-q). nia.
Qed.
