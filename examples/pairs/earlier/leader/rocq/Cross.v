From Stdlib Require Import Arith Bool Lia.
Require Import Draw Price Balance BlindReview.
Definition mismatch n r i j:= ~Hits n r i j \/ ~Hits n r j i.
Theorem opposite n k t i j : k+t<n -> 0<k -> i<j -> j<n ->
 (clash n k t i j <-> ~mismatch n (k+t+1) i j).
Proof.
 intros R K L J.
 rewrite (crossed n k t i j R K ltac:(lia) J). unfold mismatch,dist.
 rewrite !occupied by lia. destruct (Nat.leb_spec i j),(Nat.leb_spec j i);lia.
Qed.
Definition band (i:nat) := i/2.
Definition stripe (i:nat) := i mod 2.
Theorem four :
 vote 4 1 1 band /\ ~vote 4 1 1 stripe /\ seating 4 3 stripe /\ ~seating 4 3 band.
Proof.
 rewrite !vote_iff,!seating_iff by lia. unfold apart,tight,Spaced,band,stripe.
 split.
 - intros i j I J E. pose proof (Nat.div_mod i 2 ltac:(lia)). pose proof (Nat.div_mod j 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound j 2 ltac:(lia)). lia.
 - split;[intro H;specialize (H 0 2 ltac:(lia) ltac:(lia) eq_refl);lia|].
   split.
   + intros i j I J E. pose proof (Nat.div_mod i 2 ltac:(lia)). pose proof (Nat.div_mod j 2 ltac:(lia)). lia.
   + intro H. specialize (H 0 1 ltac:(lia) ltac:(lia) eq_refl). lia.
Qed.
Definition twoPrices n r m u v := n<=m*width n (n+1-r) /\ minimum n r<=u /\ minimum n r<=v.
Theorem required n k t m u v : k+t<n -> 0<k ->
 (offer n k t m /\ Protocol n (k+t+1) u v <-> twoPrices n (k+t+1) m u v).
Proof.
 intros R K. unfold twoPrices.
 rewrite vote_price,minimum_iff by lia. replace (n+1-(k+t+1)) with (n-(k+t)) by lia. tauto.
Qed.
Definition full n h := charge n h * ((n-1)/(n/h)+1)=n.
Lemma rounded n a : 0<n -> 0<a -> n<=((n-1)/a+1)*a < n+a.
Proof.
 intros N A. pose proof (Nat.div_mod (n-1) a ltac:(lia)).
 pose proof (Nat.mod_upper_bound (n-1) a ltac:(lia)).
 rewrite Nat.mul_add_distr_r,Nat.mul_1_l,Nat.mul_comm. lia.
Qed.
Theorem rectangle n h : 0<h -> h<=n ->
 (full n h <-> n<2*h \/ n mod h=0).
Proof.
 intros P H. pose proof (Nat.div_mod n h ltac:(lia)) as D.
 pose proof (Nat.mod_upper_bound n h ltac:(lia)).
 assert (Q:0<n/h) by (apply Nat.div_str_pos;lia).
 pose proof (rounded n h ltac:(lia) P) as U.
 pose proof (rounded n (n/h) ltac:(lia) Q) as V.
 unfold full,charge,width. destruct (Nat.leb_spec (2*h) n).
 - split.
   + intro E. destruct (Nat.eq_dec (n mod h) 0);[tauto|].
     assert (n/h<(n-1)/h+1) by nia. nia.
   + intros [A|A];[lia|].
     assert ((n-1)/h+1=n/h) by nia. assert ((n-1)/(n/h)+1=h) by nia. nia.
 - assert (B:n/h=1) by nia.
   rewrite B,Nat.div_1_r,Nat.div_small by lia.
   simpl;lia.
Qed.
