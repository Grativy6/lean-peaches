From Stdlib Require Import Arith Lia Bool.
Require Import TwoCovers ThreeCovers Tally Sales Cost Pairs Blocks.

Lemma saturate m d b (g:nat->Count) v :
 (forall i,i<d -> b<=sum m (g i)) ->
 (forall j,j<m -> sum d (fun i=>g i j)<=v j) ->
 sum m v<=d*b ->
 (forall i,i<d -> sum m (g i)=b) /\
 (forall j,j<m -> sum d (fun i=>g i j)=v j).
Proof.
 intros R C B. pose proof (mono_sum _ _ _ C) as D. rewrite flip_sum in D. split.
 - intros i I. symmetry. apply (tight _ _ _ R);[rewrite const;lia|auto].
 - apply (tight _ _ _ C). rewrite flip_sum. exact (Nat.le_trans _ _ _ B (lower _ _ _ R)).
Qed.

Definition mass d a f i:=entries (group d a f i).
Definition whole:Mask:=fun _=>true.
Lemma all_width m : Width m whole=m.
Proof. apply width_all. Qed.

Theorem packed e m d h s f :
 leaks e m d h s 0 f -> m=2*(d*h)+1 ->
 (forall i,i<d -> Width m (group d 0 f i)=2*h) /\
 forall j,j<m -> sum d (fun i=>mass d 0 f i j)=asN (away whole 0 j).
Proof.
 intros L M.
 apply (saturate m d (2*h) (mass d 0 f) (entries (away whole 0))).
 - intros i I. exact (use_group _ _ _ _ _ _ _ _ L I).
 - intros j J.
   assert (hit:forall i,0<mass d 0 f i j -> group d 0 f i j=true).
   { intro i. unfold mass,entries,asN. destruct (group d 0 f i j);auto;lia. }
   apply single.
   + intros i _. unfold mass,entries,asN. destruct (group d 0 f i j);lia.
   + intros i t I _ X Y. exact (single_group _ _ _ _ _ _ _ (proj1 L) J (hit _ X) (hit _ Y) I).
   + intros i _. unfold mass,entries,group,away,whole. destruct (Keep d f i j),(j=?0);cbn;lia.
 - pose proof (remove_zero m whole ltac:(lia) eq_refl) as W. rewrite all_width in W.
   change (Width m (away whole 0)<=d*(2*h));nia.
Qed.

Theorem odd_exact e d h s f i :
 leaks e (2*(d*h)+1) d h s 0 f -> i<=2*(d*h)+1 -> i mod 2=1 ->
 forall t,t<d -> diff (2*(d*h)+1) (Keep d f t) s 0 i=h.
Proof.
 intros L I O. set (m:=2*(d*h)+1).
 set (g:=fun t=>entries (rivals (Keep d f t) s 0 i)).
 set (v:=entries (rivals whole s 0 i)).
 assert (R:forall t,t<d -> h<=sum m (g t)).
 { intros t T. exact (weak _ _ _ _ _ _ (proj2 L t T) i I). }
 assert (C:forall j,j<m -> sum d (fun t=>g t j)<=v j).
 { intros j J.
   assert (hit:forall t,0<g t j -> group d 0 f t j=true).
   { intro t. unfold g,entries,asN. destruct (rivals (Keep d f t) s 0 i j) eqn:E;[|lia].
     unfold rivals in E. apply andb_true_iff in E as [A B].
     unfold group,away. rewrite A. destruct (Nat.eqb_spec j 0);[|auto].
     subst j. unfold other in B. rewrite Nat.eqb_refl in B. discriminate. }
   apply single.
   - intros t _. unfold g,entries,asN. destruct (rivals (Keep d f t) s 0 i j);lia.
   - intros x y X _ U V. exact (single_group _ _ _ _ _ _ _ (proj1 L) J (hit _ U) (hit _ V) X).
   - intros t _. unfold g,v,entries,rivals,whole. destruct (Keep d f t j),(other s 0 i j);cbn;lia. }
 assert (top:sum m v<=d*h).
 { pose proof (pair_count (d*h) whole s i ltac:(unfold paired;intros;reflexivity) O) as A.
   rewrite all_width in A. change (asN (whole 0)) with 1 in A.
   change (diff (2*(d*h)+1) whole s 0 i<=d*h);lia. }
 exact (proj1 (saturate _ _ _ _ _ R C top)).
Qed.

Theorem together_forced e d h s f i :
 leaks e (2*(d*h)+1) d h s 0 f -> i<d -> paired (2*(d*h)+1) (Keep d f i).
Proof.
 intros L I t T.
 assert (A:(2*t+1)mod 2=1) by (parityH (2*t+1);lia).
 assert (B:(2*t+2)mod 2=0) by (parityH (2*t+2);lia).
 assert (U:(S (2*t+2))mod 2=1) by (parityH (S (2*t+2));lia).
 pose proof (odd_exact _ _ _ _ _ (2*t+1) L ltac:(lia) A i I).
 pose proof (odd_exact _ _ _ _ _ (S (2*t+2)) L ltac:(lia) U i I).
 pose proof (move (2*(d*h)+1) s (2*t+1) (Keep d f i) ltac:(lia) ltac:(lia)) as X.
 pose proof (move _ s (2*t+2) (Keep d f i) ltac:(lia) T) as Y.
 replace (S (2*t+1)) with (2*t+2) in X by lia.
 rewrite A in X. rewrite B in Y. cbn [Nat.eqb] in X,Y.
 destruct (Keep d f i (2*t+1)),(Keep d f i (2*t+2));cbn [asN] in *;auto;lia.
Qed.
