From Stdlib Require Import Arith Bool Lia.
Require Import Limit Cross Draw BlindReview Price.
Definition onlyOne n c := forall i j, i<n -> j<n -> lone n c i -> lone n c j -> i=j.
Definition third n (a b:Code) i :=
 exists x y, x<n /\ y<n /\ x<>y /\ x<>i /\ y<>i /\
   forall z, z<n -> (a x=a z /\ b y=b z <-> z=i).
Definition risk n a b :=
 forall i j u, i<j -> j<u -> u<n -> third n a b i \/ third n a b j \/ third n a b u.

Lemma lone_cost n c i : lone n c i -> count c n (c i)<=1.
Proof.
 intros L. apply once. intros x y H J A B.
 pose proof (L x ltac:(lia) A). pose proof (L y J B). lia.
Qed.
Theorem one_max n d c : 2<=d -> small n ((n-1)/d+1) c ->
 bounded n d c -> onlyOne n c.
Proof.
 intros P S B i j I J U V. destruct (Nat.eq_dec (c i) (c j)) as [E|D];[apply V;auto|].
 pose proof (holes _ _ _ _ _ _ S B (S i I) (S j J) D (lone_cost _ _ _ U) (lone_cost _ _ _ V)) as T.
 rewrite Nat.mul_add_distr_r,Nat.mul_1_l in T.
 pose proof (Nat.div_mod (n-1) d ltac:(lia)). nia.
Qed.
Lemma twin n (a:Code) i :
 {lone n a i}+{exists x,x<n /\ (a x=a i /\ x<>i)}.
Proof.
 assert (D:forall x,{a x=a i /\ x<>i}+{~(a x=a i /\ x<>i)}).
 { intro x. destruct (Nat.eq_dec x i),(Nat.eq_dec (a x) (a i));[right|right|left|right];tauto. }
 destruct (any_dec _ D n) as [H|H];[right;auto|left].
 intros j J E. destruct (Nat.eq_dec j i);auto. exfalso. apply H. exists j;auto.
Defined.
Theorem third_iff n a b i : separates n a b -> i<n ->
 (third n a b i <-> ~lone n a i /\ ~lone n b i).
Proof.
 intros S I. split.
 - intros [x [y [X [Y [_ [U [V R]]]]]]].
   destruct (proj2 (R i I) eq_refl) as [A B]. split;intro H.
   + exact (U (H x X A)).
   + exact (V (H y Y B)).
 - intros [L R].
   destruct (twin n a i) as [H|X];[contradiction|]. destruct X as [x [X [A E]]].
   destruct (twin n b i) as [H|Y];[contradiction|]. destruct Y as [y [Y [B F]]].
   assert (x<>y) by (intro eq;subst y;exact (E (S _ _ X I A B))).
   exists x,y. split;[assumption|]. split;[assumption|]. split;[assumption|].
   split;[assumption|]. split;[assumption|].
   intros z Z. split; [intros [C D];symmetry;apply S;congruence|intro G;subst z;auto].
Qed.
Lemma lone_dec n a i : {lone n a i}+{~lone n a i}.
Proof.
 destruct (twin n a i) as [H|H];[left;auto|right]. destruct H as [x [X [A E]]].
 intro L. exact (E (L x X A)).
Defined.
Theorem triple n a b : separates n a b -> onlyOne n a -> onlyOne n b -> risk n a b.
Proof.
 intros S X Y i j u IJ JU U. assert (I:i<n) by lia. assert (J:j<n) by lia.
 rewrite (third_iff _ _ _ _ S I),(third_iff _ _ _ _ S J),(third_iff _ _ _ _ S U).
 pose proof (X i j I J). pose proof (X j u J U). pose proof (X i u I U).
 pose proof (Y i j I J). pose proof (Y j u J U). pose proof (Y i u I U).
 assert (i<>j) by lia. assert (j<>u) by lia. assert (i<>u) by lia.
 destruct (lone_dec n a i),(lone_dec n b i),(lone_dec n a j),(lone_dec n b j);
     tauto.
Qed.
Theorem unavoidable n k t a b : k+t<n -> 0<k ->
 2<=n-(k+t) -> 2*(n-(k+t))<=n ->
 vote n k t a -> seating n (k+t+1) b ->
 small n (charge n (n-(k+t))) a ->
 small n (minimum n (k+t+1)) b -> risk n a b.
Proof.
 intros R P L K V S X Y. apply triple; [eapply joint;eauto| |].
 - pose proof (ballot_capacity n (n-(k+t)) a ltac:(lia) (proj1 (vote_iff _ _ _ _ R P) V)) as B.
   unfold charge,width in X. unfold width in B. rewrite (proj2 (Nat.leb_le _ _) K) in X,B.
   exact (one_max _ _ _ L X B).
 - apply (seating_iff n (k+t+1) b ltac:(lia)) in S. unfold minimum in Y.
   replace (n+1-(k+t+1)) with (n-(k+t)) in S,Y by lia.
   assert (2<=n/(n-(k+t))) by (apply Nat.div_le_lower_bound;nia).
   apply (one_max _ _ _ H Y). apply seat_capacity;auto;lia.
Qed.
