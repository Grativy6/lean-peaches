From Stdlib Require Import Arith Bool Lia.
Definition Line := nat->bool.
Definition Press := nat->Line.
Definition Head := nat->nat.
Fixpoint marks (f:Line) a n :=
 match n with O=>0 | S t=>marks f a t+(if f (a+t) then 1 else 0) end.
Definition label f t:=marks f 0 (t+1).
Definition quiet N k (v:Head) :=
 forall x, x<N -> exists a, a<=x /\ x<a+k /\ a+k<=N /\
   forall y,a<=y -> y<a+k -> v x=v y.
Definition internal N (f:Line) := forall i, f i=true -> 0<i<N.
Definition legal N k (f:Line) :=
 (forall i, f i=true -> k<=i /\ i+k<=N) /\
 forall i j,i<j -> f i=true -> f j=true -> i+k<=j.
Fixpoint combine (p:Press) q : Line :=
 match q with O=>fun _=>false | S d=>fun i=>combine p d i || p d i end.
Definition valid N k q (p:Press) := forall j,j<q -> legal N k (p j).
Definition indist (p:Press) q x y := forall j,j<q -> label (p j) x=label (p j) y.
Lemma cat f a m n : marks f a (m+n)=marks f a m+marks f (a+m) n.
Proof.
 induction n; [rewrite Nat.add_0_r;cbn [marks];lia|].
 rewrite Nat.add_succ_r. cbn [marks]. rewrite IHn,Nat.add_assoc. lia.
Qed.
Lemma short f a n : marks f a n<=n.
Proof. induction n; cbn [marks];[lia|destruct (f (a+n));lia]. Qed.
Lemma none_iff f a n : marks f a n=0 <-> forall i,a<=i -> i<a+n -> f i<>true.
Proof.
 induction n; cbn [marks]; [split;intros;lia|].
 split.
 - intros H i L R. destruct (f (a+n)) eqn:E; [lia|].
   destruct (Nat.eq_dec i (a+n)); [subst;congruence|].
   apply (proj1 IHn ltac:(lia) i L);lia.
 - intro H. assert (Z:marks f a n=0) by (apply IHn;intros;apply H;lia).
   specialize (H (a+n) ltac:(lia) ltac:(lia)). destruct (f (a+n));[contradiction|lia].
Qed.
Lemma separate f x y : x<=y -> (label f x=label f y <-> forall i,x<i -> i<=y -> f i<>true).
Proof.
 intro L. unfold label.
 replace (y+1) with (x+1+(y-x)) by lia. rewrite (cat f 0 (x+1) (y-x)),Nat.add_0_l.
 split.
 - intros E i A B. apply (proj1 (none_iff f (x+1) (y-x)) ltac:(lia) i); lia.
 - intro H. assert (Z:marks f (x+1) (y-x)=0) by (apply none_iff;intros;apply H;lia). lia.
Qed.
Lemma appeared p q i : combine p q i=true <-> exists j,j<q /\ p j i=true.
Proof.
 induction q; cbn [combine].
 - split;[discriminate|intros [j [J _]];lia].
 - rewrite orb_true_iff,IHq. split.
   + intros [[j [J T]]|T];[exists j|exists q];split;auto.
   + intros [j [J T]]. destruct (Nat.eq_dec j q);[subst;tauto|left;exists j;split;auto;lia].
Qed.
Theorem joined p q x y : label (combine p q) x=label (combine p q) y <-> indist p q x y.
Proof.
 assert (H: forall u v,u<=v -> (label (combine p q) u=label (combine p q) v <-> indist p q u v)).
 { intros u v L. rewrite separate by auto. split.
   - intros E j J. apply separate;[exact L|]. intros i A B C.
     apply (E i A B). apply appeared. now exists j.
   - intros E i A B C. apply appeared in C as [j [J T]].
     exact (proj1 (separate (p j) u v L) (E j J) i A B T). }
 destruct (le_ge_dec x y) as [L|L];[apply H;auto|].
 split.
 - intros E j J. symmetry. apply (proj1 (H y x L));auto.
 - intro E. symmetry. apply (proj2 (H y x L)). intros j J; symmetry;auto.
Qed.
Lemma previous (f:Line) x :
 exists a,a<=x /\ (a=0 \/ f a=true) /\ forall i,a<i -> i<=x -> f i<>true.
Proof.
 induction x as [|x [a [A [B E]]]]; [exists 0;repeat split;auto;intros;lia|].
 destruct (f (S x)) eqn:T.
 - exists (S x). split;[lia|]. split;[tauto|intros;lia].
 - exists a. split;[lia|]. split;[exact B|]. intros i I J.
   destruct (Nat.eq_dec i (S x));[subst;congruence|apply E;lia].
Qed.
Theorem quiet_of N k f : 0<k -> k<=N -> legal N k f -> quiet N k (label f).
Proof.
 intros K J [edges spacing] x X.
 destruct (previous f x) as [a [ax [C E]]].
 assert (B:a+k<=N) by (destruct C as [Z|H];[lia|apply (edges a H)]).
 assert (far:forall i,a<i -> f i=true -> a+k<=i).
 { intros i I T. destruct C as [Z|H]; [specialize (edges i T);lia|apply spacing;auto]. }
 set (b:=Nat.max a (x+1-k)).
 assert (constant:forall y,b<=y -> y<b+k -> label f a=label f y).
 { unfold b. intros y L Y. apply separate;[lia|]. intros i I P T.
   specialize (far i I T). apply (E i I); [lia|exact T]. }
 exists b. unfold b in *. repeat split; try lia. intros y L H.
 transitivity (label f a); [symmetry|]; apply constant;lia.
Qed.
Lemma margins N k f x : quiet N k (label f) -> x<N ->
 exists a,a<=x /\ x<a+k /\ a+k<=N /\ forall i,a<i -> i<a+k -> f i<>true.
Proof.
 intros H X. destruct (H x X) as [a [A [B [C E]]]].
 exists a. repeat split;try lia. intros i I J.
 refine (proj1 (separate f a i ltac:(lia)) _ i I ltac:(lia)).
 rewrite <-(E a),<-(E i) by lia. reflexivity.
Qed.
Theorem legal_of N k f : quiet N k (label f) -> internal N f -> legal N k f.
Proof.
 intros H V.
 assert (right:forall i,f i=true -> i+k<=N /\ forall j,i<j -> f j=true -> i+k<=j).
 { intros i T. destruct (margins N k f i H (proj2 (V i T))) as [a [A [B [C E]]]].
   assert (a=i) by (destruct (Nat.eq_dec a i);[auto|exfalso;apply (E i ltac:(lia) B T)]).
   subst a. split;[exact C|]. intros j I J. destruct (le_lt_dec (i+k) j); [auto|contradict J;apply E;auto]. }
 split.
 - intros i I. pose proof (V i I).
   destruct (margins N k f (i-1) H ltac:(lia)) as [a [A [B [C E]]]].
   split;[|exact (proj1 (right i I))]. destruct (le_lt_dec k i);[assumption|exfalso;exact (E i ltac:(lia) ltac:(lia) I)].
 - intros i j L I J. exact (proj2 (right i I) j L J).
Qed.
