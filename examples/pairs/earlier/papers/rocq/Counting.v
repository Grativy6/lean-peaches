From Stdlib Require Import Arith Bool Lia.
Require Import Columns.
Definition slots N k := N+1-2*k.
Definition groups p q N := 1+marks (combine p q) 0 N.
Definition bound d r k q := 1+(d*Nat.min k q+Nat.min r q).
Definition reach N k q t := exists p,valid N k q p /\ t<=groups p q N.

Lemma one N k f a n : legal N k f -> n<=k -> marks f a n<=1.
Proof.
 intros [_ H]. induction n;cbn [marks];[lia|]. intro L.
 destruct (f (a+n)) eqn:E;[|specialize (IHn ltac:(lia));lia].
 assert (marks f a n=0).
 { apply none_iff. intros i A B T. specialize (H _ _ B T E);lia. }
 lia.
Qed.
Lemma subadd p q a n :
 marks (combine p (S q)) a n <= marks (combine p q) a n + marks (p q) a n.
Proof.
 induction n;cbn [marks];[lia|].
 change (combine p (S q) (a+n)) with (combine p q (a+n) || p q (a+n)).
 destruct (combine p q (a+n)),(p q (a+n));cbn [orb];lia.
Qed.
Lemma block N k q p a n : valid N k q p -> n<=k -> marks (combine p q) a n<=Nat.min n q.
Proof.
 intros H W. pose proof (short (combine p q) a n) as L.
 assert (C:marks (combine p q) a n<=q).
 { clear L. induction q as [|q IH].
   - apply Nat.le_0_r. apply none_iff. intros i _ _;discriminate.
   - assert (V:valid N k q p) by (intros i I;apply H;lia). specialize (IH V).
     pose proof (one _ _ _ a n (H q ltac:(lia)) W). pose proof (subadd p q a n);lia. }
 lia.
Qed.
Lemma compress N k (f:Line) :
 (forall i, f i=true -> k<=i /\ i+k<=N) -> 0<k -> k<=N ->
 marks f 0 N=marks f k (slots N k).
Proof.
 intros H K L. unfold slots. set (m:=N+1-2*k).
 assert (B:k+m<=N) by (unfold m;lia).
 assert (A:marks f 0 k=0) by (apply none_iff;intros i _ J T; specialize(H i T);lia).
 assert (Z:marks f (k+m) (N-(k+m))=0).
 { apply none_iff. intros i I J T. specialize(H i T). unfold m in I;lia. }
 pose proof (cat f 0 (k+m) (N-(k+m))) as E.
 replace (k+m+(N-(k+m))) with N in E by lia.
 rewrite (cat f 0 k m),A in E. cbn [Nat.add] in E. lia.
Qed.
Lemma frame N k q p : valid N k q p -> forall i,combine p q i=true -> k<=i /\ i+k<=N.
Proof.
 intros H i T. apply appeared in T as [j [J Y]]. exact (proj1 (H j J) _ Y).
Qed.
Lemma cap N k q p d r : valid N k q p -> r<=k ->
 marks (combine p q) k (d*k+r)<=d*Nat.min k q+Nat.min r q.
Proof.
 intros H W.
 assert (U:marks (combine p q) k (d*k)<=d*Nat.min k q).
 { induction d as [|d IH]; [cbn [Nat.mul marks];lia|].
   rewrite !Nat.mul_succ_l,cat. apply Nat.add_le_mono;[exact IH|eapply block; eauto]. }
 rewrite cat. apply Nat.add_le_mono;[exact U|eapply block; eauto].
Qed.

Lemma realized (f:Line) N z : 0<N -> f 0<>true ->
 ((exists x,x<N /\ label f x=z) <-> z<=marks f 0 N).
Proof.
 intros P Z. split.
 - intros [x [X <-]]. unfold label. pose proof (cat f 0 (x+1) (N-(x+1))) as L.
   replace (x+1+(N-(x+1))) with N in L by lia. lia.
 - induction N as [|n IH]; [lia|]. intro L.
   destruct (Nat.eq_dec z (marks f 0 (S n))) as [E|D].
   + exists n. split;[lia|]. unfold label. rewrite Nat.add_1_r. auto.
   + cbn [marks] in L,D. assert (B:0<n).
     { destruct n; [|lia]. cbn [Nat.add marks] in L,D. destruct (f 0);[contradiction|lia]. }
     assert (C:z<=marks f 0 n) by (destruct (f (0+n));lia).
     destruct (IH B C) as [x [X Y]]. exists x. split;[lia|auto].
Qed.
Theorem ranks N k q p z : 0<k -> k<=N -> valid N k q p ->
 ((exists x,x<N /\ label (combine p q) x=z) <-> z<groups p q N).
Proof.
 intros K L V.
 assert (Z:combine p q 0<>true) by (intro T;pose proof (frame _ _ _ _ V 0 T);lia).
 rewrite (realized (combine p q) N z ltac:(lia) Z). unfold groups. lia.
Qed.
