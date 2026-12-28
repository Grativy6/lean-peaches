From Stdlib Require Import Arith Bool ZArith Lia.
Definition Row:=nat->Z.
Definition Fits n (r x:Row) :=
 (forall i, i<n -> (0<=x i)%Z) /\
 (forall i, i<n -> (x i+x (S i))%Z=r i) /\ x n=x 0.
Fixpoint walk (r:Row)(t:Z)(i:nat):Z :=
 match i with O=>t | S j=>(r j-walk r t j)%Z end.
Lemma forced n r x : Fits n r x -> forall i,i<=n -> x i=walk r (x 0) i.
Proof.
 intros [_ [H _]] i. induction i as [|i IH]; intro I; [reflexivity|].
 cbn [walk]. rewrite <-IH by lia. specialize (H i I). lia.
Qed.
Lemma twice i : i = 2*(i/2)+i mod 2 /\ i mod 2<2.
Proof. split;[apply Nat.div_mod|apply Nat.mod_upper_bound];lia. Qed.
Lemma alternate r t i : walk r t i =
 if i mod 2 =? 0 then (walk r 0 i + t)%Z else (walk r 0 i - t)%Z.
Proof.
 induction i as [|i IH]; [cbn;lia|].
 cbn [walk]. rewrite IH. pose proof (twice i). pose proof (twice (S i)).
 destruct (i mod 2 =? 0) eqn:X,(S i mod 2 =? 0) eqn:Y;
   first [apply Nat.eqb_eq in X|apply Nat.eqb_neq in X];
   first [apply Nat.eqb_eq in Y|apply Nat.eqb_neq in Y];lia.
Qed.
Theorem stall_iff n r x y : Fits n r x -> Fits n r y ->
 forall i,i<n -> (x i=y i <-> x 0=y 0).
Proof.
 intros X Y i I. rewrite (forced _ _ _ X i),(forced _ _ _ Y i) by lia.
 rewrite (alternate r (x 0)),(alternate r (y 0)). destruct (i mod 2 =? 0);lia.
Qed.
Theorem pair_iff n r x y : Fits n r x -> Fits n r y ->
 forall i j,i<n -> j<n ->
 ((x i+x j)%Z=(y i+y j)%Z <-> i mod 2<>j mod 2 \/ x 0=y 0).
Proof.
 intros X Y i j I J.
 rewrite (forced _ _ _ X i),(forced _ _ _ X j),(forced _ _ _ Y i),(forced _ _ _ Y j) by lia.
 rewrite (alternate r (x 0) i),(alternate r (x 0) j),(alternate r (y 0) i),(alternate r (y 0) j).
 pose proof (twice i). pose proof (twice j).
 destruct (i mod 2 =? 0) eqn:F,(j mod 2 =? 0) eqn:G;
   first [apply Nat.eqb_eq in F|apply Nat.eqb_neq in F];
   first [apply Nat.eqb_eq in G|apply Nat.eqb_neq in G];lia.
Qed.
Definition feasible n r t := exists x,Fits n r x /\ x 0=t.
Lemma fill n r t : Fits n r (walk r t) <-> feasible n r t.
Proof.
 split; [intro X;exists (walk r t);auto|].
 intros [x [X <-]]. pose proof (forced _ _ _ X) as H.
 destruct X as [A [B C]]. split.
 - intros i I. rewrite <-H by lia. now apply A.
 - split.
   + intros i I. rewrite <-H,<-H by lia. now apply B.
   + rewrite <-H by lia. exact C.
Qed.
Theorem segment n r a b t : feasible n r a -> feasible n r b ->
 (a<=t)%Z -> (t<=b)%Z -> feasible n r t.
Proof.
 intros A B U V. apply fill in A,B. apply fill. split.
 - intros i I. pose proof (proj1 A i I) as X. pose proof (proj1 B i I) as Y.
   rewrite (alternate r a i) in X. rewrite (alternate r b i) in Y.
   rewrite (alternate r t i). destruct (i mod 2 =? 0);lia.
 - split.
   + intros i _. cbn [walk]. lia.
   + pose proof (proj2 (proj2 A)) as X. pose proof (proj2 (proj2 B)) as Y.
     cbn [walk] in X,Y |- *. rewrite (alternate r a n) in X. rewrite (alternate r b n) in Y.
     rewrite (alternate r t n). destruct (n mod 2 =? 0);lia.
Qed.
