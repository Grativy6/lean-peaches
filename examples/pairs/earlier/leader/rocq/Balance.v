From Stdlib Require Import Arith Bool Lia.
Require Import Draw Price Capacity.
Definition roomFor n m w (c:Code) :=
 exists g:nat->nat->nat, (forall u,u<m -> forall x,x<w -> g u x<n /\ c (g u x)=u) /\
 forall u,u<m -> forall x,x<w -> forall y,y<w -> g u x=g u y -> x=y.
Definition privateVote n k t m w :=
 exists c,small n m c /\ vote n k t c /\ roomFor n m w c.
Definition even n m i := i*m/n.
Definition start n m u := (u*n+(m-1))/m.
Lemma fit_even n m : 0<m -> small n m (even n m).
Proof. intros M i I. apply Nat.Div0.div_lt_upper_bound. nia. Qed.
Lemma tight_even n h m : n<=m*width n h -> tight n h (even n m).
Proof.
 intros B i j L J E. unfold even in E.
 pose proof (Nat.div_mod (i*m) n ltac:(lia)) as D.
 pose proof (Nat.div_mod (j*m) n ltac:(lia)).
 pose proof (Nat.mod_upper_bound (j*m) n ltac:(lia)).
 rewrite E in D. assert (j*m<i*m+n) by lia.
 assert (j<i+width n h) by nia.
 unfold width in *. destruct (Nat.leb_spec (2*h) n);lia.
Qed.
Lemma start_here n m w u x : 0<m -> m*w<=n -> u<m -> x<w ->
 start n m u+x<n /\ even n m (start n m u+x)=u.
Proof.
 intros P A L W. set (z:=u*n+(m-1)).
 pose proof (Nat.div_mod z m ltac:(lia)) as D.
 pose proof (Nat.mod_upper_bound z m ltac:(lia)).
 assert (T:u*n<=m*(z/m)<u*n+m) by (unfold z in *;lia).
 assert (R:u*n<=(z/m+x)*m<u*n+n) by nia.
 unfold start,even. fold z.
 split;[nia|].
 assert (U:u<=(z/m+x)*m/n) by (apply Nat.div_le_lower_bound;nia).
 assert (V:(z/m+x)*m/n<S u) by (apply Nat.Div0.div_lt_upper_bound;nia).
 lia.
Qed.
Lemma room_even n m w : 0<m -> m*w<=n -> roomFor n m w (even n m).
Proof.
 intros P A. exists (fun u x=>start n m u+x). split.
 - intros. eapply start_here; eauto.
 - intros. lia.
Qed.
Lemma area n m w c : 0<m -> 0<w -> roomFor n m w c -> m*w<=n.
Proof.
 intros M W [g [member distinct]].
 set (f:=fun i=>g (i/w) (i mod w)).
 assert (q:forall i,i<m*w -> i/w<m) by (intros; apply Nat.Div0.div_lt_upper_bound;nia).
 assert (r:forall i,i mod w<w) by (intros;apply Nat.mod_upper_bound;lia).
 assert (s:forall i,i<m*w -> f i<n) by (intros i I;exact (proj1 (member _ (q i I) _ (r i)))).
 assert (inj:forall i j,i<j -> j<m*w -> f i=f j -> m*w<=j-i /\ m*w<=m*w+i-j).
 { intros i j L J E. unfold f in E.
   pose proof (proj2 (member _ (q i ltac:(lia)) _ (r i))) as T.
   rewrite E,(proj2 (member _ (q j J) _ (r j))) in T. rewrite T in E.
   pose proof (distinct _ (q i ltac:(lia)) _ (r i) _ (r j) E) as B.
   pose proof (Nat.div_mod j w ltac:(lia)) as D. rewrite T,<-B in D.
   pose proof (Nat.div_mod i w ltac:(lia));lia. }
 pose proof (capacity (m*w) (m*w) n f ltac:(nia) s inj) as Y.
 rewrite Nat.div_same,Nat.mul_1_r in Y by nia. exact Y.
Qed.
Theorem privacy_iff n k t m w : k+t<n -> 0<k -> 0<m -> 0<w ->
 (privateVote n k t m w <-> n<=m*width n (n-(k+t)) /\ m*w<=n).
Proof.
 intros R K P L. split.
 - intros [c [S [G B]]]. split.
   + apply (vote_price n k t m R K). exists c;auto.
   + exact (area _ _ _ _ P L B).
 - intros [A B]. exists (even n m). split;[now apply fit_even|].
   split;[apply (vote_iff _ _ _ _ R K);now apply tight_even|now apply room_even].
Qed.
