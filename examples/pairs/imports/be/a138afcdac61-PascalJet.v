From Stdlib Require Import Arith PeanoNat ZArith List Bool Lia.
Require Import PolynomialRows Pinch Track.
Require RowScale FlatRoster.
Import ListNotations.
Open Scope Z_scope.

(* The equality i*a=q*d keeps only odd denominators in the intended range.
   Its proof needs no assumption about the powers of two in i. *)
Definition rate q i := q / Z.gcd q i.
Definition cost q i := i / Z.gcd q i.
Lemma rate_ok q i : 0<i -> i*rate q i=q*cost q i.
Proof.
 intro h. unfold rate,cost. set (g:=Z.gcd q i).
 assert (nz:g<>0) by (unfold g;intro e;apply Z.gcd_eq_0 in e;lia).
 assert (a:g*(q/g)=q).
 { symmetry. apply Z.div_exact;[auto|apply Z.mod_divide; [auto|apply Z.gcd_divide_l]]. }
 assert (b:g*(i/g)=i).
 { symmetry. apply Z.div_exact;[auto|apply Z.mod_divide; [auto|apply Z.gcd_divide_r]]. }
 apply (proj1 (Z.mul_cancel_l _ _ g nz)).
 replace (g*(i*(q/g))) with (i*(g*(q/g))) by ring.
 replace (g*(q*(i/g))) with (q*(g*(i/g))) by ring. rewrite a,b. ring.
Qed.

Definition C n k := Z.of_nat (FlatRoster.bin n k).
Definition Sums n k := Z.of_nat (RowScale.ways n k).
Lemma up q c n k t : Z.of_nat (S n)=q*(c+t) ->
  let i:=Z.of_nat (S k) in
  let a:=rate q i in let d:=cost q i in
    (a*c-d+a*t)*C n k=d*C n (S k).
Proof.
 intro row. cbv zeta. pose proof (FlatRoster.count n k) as h.
 rewrite FlatRoster.next in h. apply (f_equal Z.of_nat) in h.
 rewrite !Nat2Z.inj_mul,Nat2Z.inj_add,row in h. fold (C n k) (C n (S k)) in h.
 set (i:=Z.of_nat (S k)) in *. assert (pos:0<i) by (unfold i;lia).
 apply (proj1 (Z.mul_cancel_l _ _ i ltac:(lia))).
 replace (i*((rate q i*c-cost q i+rate q i*t)*C n k))
   with ((i*rate q i)*(c+t)*C n k-cost q i*(i*C n k)) by ring.
 rewrite (rate_ok _ i pos).
 replace (q*cost q i*(c+t)*C n k) with (cost q i*(q*(c+t)*C n k)) by ring.
 rewrite <-h. ring.
Qed.

Record Packet := mk { den:Z; term:list Z; value:list Z }.
Definition begin : Packet := mk 1 (1::repeat 0 14) (1::repeat 0 14).
Definition move m q c k (s:Packet) :=
  let i:=Z.of_nat (S k) in
  let a:=rate q i in let d:=cost q i in
  let w:=twist m (a*c-d) a 0 (term s) in
  mk (low m (d*den s)) w (combine m d (value s) w).

Definition valid m q c k s :=
  exists D f g, agrees m D (den s) /\ tracks m (term s) f /\ tracks m (value s) g /\
  forall n t,Z.of_nat (S n)=q*(c+t) ->
    f t=D*C n k /\ g t=D*Sums n k.

Lemma initial m q c : valid m q c 0 begin.
Proof.
 exists 1,(fun _=>1),(fun _=>1). split; [apply refl|]. split;[apply starts|].
 split;[apply starts|]. intros n t _. unfold C. rewrite FlatRoster.left. split;reflexivity.
Qed.
Lemma advance m q c k s : valid m q c k s -> valid m q c (S k) (move m q c k s).
Proof.
 intros [D [f [g [a [b [e ok]]]]]].
 set (u:=rate q (Z.of_nat (S k))). set (d:=cost q (Z.of_nat (S k))).
 pose (f':=fun t=>0+(u*c-d+u*t)*f t).
 pose proof (twisted m (u*c-d) u _ f 0 0 b (refl _ _)) as track.
 exists (d*D),f',(fun t=>d*g t+f' t). split.
 - apply cut,weight. assumption.
 - split;[exact track|]. split;[apply combined;[exact e|exact track]|].
   intros n t row. destruct (ok _ _ row) as [p h].
   assert (coef:f' t=d*D*C n (S k)).
   { unfold f'. rewrite p.
     pose proof (up q c n k t row) as z. cbv zeta in z. fold u d in z.
     replace (d*D*C n (S k)) with (D*(d*C n (S k))) by ring.
     rewrite <-z. ring. }
   split;[assumption|].
   assert (step:Sums n (S k)=Sums n k+C n (S k)) by
     (unfold Sums,C;cbn [RowScale.ways];rewrite Nat2Z.inj_add;auto).
   rewrite step,h,coef. ring.
Qed.
