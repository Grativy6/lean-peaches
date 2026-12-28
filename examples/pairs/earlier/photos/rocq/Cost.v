From Stdlib Require Import Arith Lia Bool.
Require Import TwoCovers ThreeCovers Tally Sales.

Definition sole m d a f:=a<m /\ forall j,j<m->(Keep d f d j=true <-> j=a).
Definition protect (e:bool) m h s a p:=if e then strong m h s a p else safe m h s a p.
Definition leaks e m d h s a f:=sole m d a f /\ forall i,i<d->protect e m h s a (Keep d f i).
Definition can e m d h s b:=exists a f,leaks e m d h s a f /\ Limit m d b f.
Definition group d a f i:=away (Keep d f i) a.

Lemma weak e m h s a p : protect e m h s a p -> safe m h s a p.
Proof. destruct e; unfold protect,strong;tauto. Qed.
Lemma remains m d a f : sole m d a f -> forall i,Keep d f i a=true.
Proof.
 intros [I H] i. apply keep_iff. intros k K _.
 apply (proj1 (all_iff d f a) (proj2 (H a I) eq_refl));auto.
Qed.
Lemma omitted m d a f j i : sole m d a f -> j<m -> Keep d f i j=true -> j<>a -> f i j=false.
Proof.
 intros [_ H] J Z D. destruct (f i j) eqn:E;[|auto]. exfalso. apply D.
 apply (H j J). apply all_iff. intros u U. destruct (Nat.eq_dec u i);[subst;auto|].
 exact (proj1 (keep_iff _ _ _ _) Z u U n).
Qed.
Lemma single_group m d a f j i t : sole m d a f -> j<m ->
 group d a f i j=true -> group d a f t j=true -> i<d -> i=t.
Proof.
 intros L J P Q I. unfold group,away in P,Q.
 apply andb_true_iff in P as [X Y]. apply negb_true_iff in Y. apply Nat.eqb_neq in Y.
 apply andb_true_iff in Q as [Z _]. destruct (Nat.eq_dec i t);[auto|].
 pose proof (omitted _ _ _ _ _ _ L J X Y).
 pose proof (proj1 (keep_iff _ _ _ _) Z i I n). congruence.
Qed.
Lemma use_group e m d h s a f i : leaks e m d h s a f -> i<d ->
 2*h<=Width m (group d a f i).
Proof.
 intros [[A _] H] I. exact (missing _ _ _ _ _ A (weak _ _ _ _ _ _ (H i I))).
Qed.
Definition rivalMass d a f u i j:=if i=?u then 0 else asN (group d a f i j).
Lemma marked d u c : sum d (fun i=>if i=?u then c else 0)=if u<?d then c else 0.
Proof.
 induction d.
 - destruct (Nat.ltb_spec u 0);[lia|reflexivity].
 - rewrite add,IHd. destruct (Nat.ltb_spec u (S d)),(Nat.ltb_spec u d),(Nat.eqb_spec d u);lia.
Qed.
Lemma pack e m d h s a f u (p:Mask) : leaks e m d h s a f -> p a=true ->
 (forall i,i<d -> i<>u -> forall j,j<m -> group d a f i j=true -> p j=true) ->
 1+d*(2*h)<= Width m p + (if u<?d then 2*h else 0).
Proof.
 intros L actual inc. set (g:=rivalMass d a f u).
 assert (each:forall k,k<d -> 2*h<=sum m (g k)+(if k=?u then 2*h else 0)).
 { intros k K. unfold g,rivalMass. destruct (Nat.eqb_spec k u);[lia|].
   rewrite Nat.add_0_r. exact (use_group _ _ _ _ _ _ _ _ L K). }
 assert (point:forall j,j<m -> mark a j+sum d (fun k=>g k j)<=asN (p j)).
 { intros j J.
   assert (gt:forall k,0<g k j -> k<>u /\ group d a f k j=true).
   { unfold g,rivalMass,asN. intro k. destruct (Nat.eqb_spec k u),(group d a f k j);intuition lia. }
   unfold mark. destruct (Nat.eqb_spec j a).
   - subst j. assert (Z:sum d (fun k=>g k a)<=d*0).
     { apply upper. intros k _. unfold g,rivalMass,group,away. rewrite Nat.eqb_refl.
       cbn [negb]. rewrite andb_false_r. destruct (k=?u);cbn [asN];lia. }
     rewrite actual. cbn [asN]. lia.
   - rewrite Nat.add_0_l. apply single.
     + intros i _. unfold g,rivalMass,asN. destruct (i=?u),(group d a f i j);lia.
     + intros i t I T X Y. exact (single_group _ _ _ _ _ _ _ (proj1 L) J (proj2 (gt _ X)) (proj2 (gt _ Y)) I).
     + intros i I. destruct (lt_dec 0 (g i j)).
       * destruct (gt _ l) as [X Y]. rewrite (inc i I X j J Y). unfold g,rivalMass.
         rewrite Y. destruct (i=?u);cbn [asN];lia.
       * lia. }
 pose proof (mono_sum _ _ _ point) as P.
 rewrite sum_add,at_mark,(proj2 (Nat.ltb_lt _ _) (proj1 (proj1 L))),flip_sum in P.
 pose proof (lower _ _ _ each) as T. rewrite sum_add,marked in T.
 change (1+d*(2*h)<=sum m (fun j=>asN (p j))+(if u<?d then 2*h else 0)). lia.
Qed.
Theorem limits e m d h s a f : leaks e m d h s a f ->
 1+d*(2*h)<=m /\ forall i,i<d -> 1+d*(2*h)<=Width m (f i)+2*h.
Proof.
 intro L. split.
 - pose proof (pack _ _ _ _ _ _ _ d (fun _=>true) L eq_refl ltac:(auto)) as U.
   rewrite width_all in U. destruct (Nat.ltb_spec d d);lia.
 - intros i I. pose proof (proj1 (all_iff d f a) (proj2 (proj2 (proj1 L) a (proj1 (proj1 L))) eq_refl) i I) as X.
   assert (inc:forall t,t<d -> t<>i -> forall j,j<m -> group d a f t j=true -> f i j=true).
   { intros t T ne j J Y. unfold group,away in Y. apply andb_true_iff in Y as [W _].
     exact (proj1 (keep_iff _ _ _ _) W i I ltac:(lia)). }
   pose proof (pack _ _ _ _ _ _ _ _ _ L X inc) as U. rewrite (proj2 (Nat.ltb_lt i d) I) in U. auto.
Qed.
