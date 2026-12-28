From Stdlib Require Import Arith Bool Lia.
Require Import Fair Columns Edition.
Definition step c x := if x <? c then 0 else 1.
Theorem two_runs N k c (f:Head) : 0<k -> k<=c -> c+k<=N ->
 (forall x y, (x<c <-> y<c) -> f x=f y) -> quiet N k f.
Proof.
 intros K L R H x X. destruct (lt_dec x c).
 - exists (Nat.min x (c-k)). repeat split;try lia. intros y A B. apply H;lia.
 - exists (Nat.min x (N-k)). repeat split;try lia. intros y A B. apply H;lia.
Qed.
Lemma test c x y : (x<c <-> y<c) -> (x <? c)=(y <? c).
Proof.
 intro H. destruct (x <? c) eqn:E,(y <? c) eqn:F;try reflexivity;
  first [apply Nat.ltb_lt in E|apply Nat.ltb_ge in E];
  first [apply Nat.ltb_lt in F|apply Nat.ltb_ge in F];lia.
Qed.
Theorem papers k : 0<k ->
 quiet (2*k+1) k (fun t=>first k (ledger k t)) /\
 quiet (2*k+1) k (fun t=>second k (ledger k t)).
Proof.
 intro K. split.
 - apply two_runs with (c:=k+1); try lia.
   intros x y H. rewrite (proj1 (bands k x)),(proj1 (bands k y)).
   destruct (k <? x) eqn:E,(k <? y) eqn:F;try reflexivity;
    first [apply Nat.ltb_lt in E|apply Nat.ltb_ge in E];
    first [apply Nat.ltb_lt in F|apply Nat.ltb_ge in F];lia.
 - apply two_runs with (c:=k); try lia. intros x y H.
   rewrite (proj2 (bands k x)),(proj2 (bands k y)),(test _ _ _ H). reflexivity.
Qed.
Definition isolates N k q x :=
 exists f:nat->Head, (forall j,j<q -> quiet N k (f j)) /\
 forall y,y<N -> (forall j,j<q -> f j x=f j y) -> y=x.
Lemma min_papers N k q x :
 2<=k -> k<=N -> x<N -> isolates N k q x -> 2<=q.
Proof.
 intros T B X [f [V O]]. destruct (Nat.eq_dec q 0).
 - pose proof (O 0 ltac:(lia) ltac:(intros;lia)).
   pose proof (O 1 ltac:(lia) ltac:(intros;lia)). lia.
 - destruct (V 0 ltac:(lia) x X) as [a [I [J [K C]]]].
   destruct (le_dec 2 q);[assumption|].
   assert (E:forall y,a<=y -> y<a+k -> y=x).
   { intros y L R. apply O;[lia|]. intros j H. replace j with 0 by lia. apply C;auto. }
   pose proof (E a ltac:(lia) ltac:(lia)). pose proof (E (a+1) ltac:(lia) ltac:(lia)). lia.
Qed.
Lemma step_quiet N k c : 0<k -> k<=c -> c+k<=N -> quiet N k (step c).
Proof.
 intros K L R. apply (two_runs _ _ _ _ K L R). intros x y E. unfold step. rewrite (test _ _ _ E). auto.
Qed.
Theorem core N k q x : 2<=k -> k<=N -> x<N ->
 (isolates N k q x <-> 2<=q /\ k<=x /\ x+k<N).
Proof.
 intros T B X. split.
 - intro A. split; [exact (min_papers _ _ _ _ T B X A)|].
   destruct A as [f [V O]].
   assert (L:forall y,y<k -> x<k -> y=x).
   { intros y Y E. apply O;[lia|]. intros j J.
     destruct (V j J 0 ltac:(lia)) as [u [I [_ [_ C]]]].
     transitivity (f j 0);[symmetry|];apply C;lia. }
   assert (R:forall y,N<=y+k -> y<N -> N<=x+k -> y=x).
   { intros y Y P E. apply O;[lia|]. intros j J.
     destruct (V j J (N-1) ltac:(lia)) as [u [_ [I [D C]]]].
     transitivity (f j (N-1));[symmetry|];apply C;lia. }
   pose proof (L 0 ltac:(lia)). pose proof (L 1 ltac:(lia)).
   pose proof (R (N-1) ltac:(lia) ltac:(lia)). pose proof (R (N-2) ltac:(lia) ltac:(lia)). lia.
 - intros [Q [L R]]. exists (fun j=>step (if j =? 0 then x else x+1)). split.
   + intros j _. destruct (j =? 0); apply step_quiet;lia.
   + intros y _ C. pose proof (C 0 ltac:(lia)) as A. pose proof (C 1 ltac:(lia)) as D.
     change (step x x=step x y) in A. change (step (x+1) x=step (x+1) y) in D.
     unfold step in A,D. rewrite Nat.ltb_irrefl in A.
     rewrite (proj2 (Nat.ltb_lt x (x+1)) ltac:(lia)) in D.
     destruct (y <? x) eqn:E;[discriminate|apply Nat.ltb_ge in E].
     destruct (y <? x+1) eqn:F;[apply Nat.ltb_lt in F;lia|discriminate].
Qed.
