From Stdlib Require Import Arith Lia Bool.
Require Import TwoCovers ThreeCovers Tally Sales Cost Pairs Blocks Tight.

Definition design m d h f:=
 sole m d 0 f /\ forall i,i<d -> paired m (Keep d f i) /\ Width m (Keep d f i)=2*h+1.
Definition size d h:=2*(d*h)+1.
Definition owner m d (f:Album) :=
 forall j,j<m -> j<>0 -> exists i,i<d /\ f i j=false /\ forall t,t<d -> t<>i -> f t j=true.

Theorem design_iff e d h s f :
 leaks e (size d h) d h s 0 f <-> design (size d h) d h f.
Proof.
 split.
 - intro H. split;[exact (proj1 H)|]. intros i I. split.
   + exact (together_forced _ _ _ _ _ i H I).
   + pose proof (proj1 (packed _ _ _ _ _ _ H eq_refl) _ I) as E.
     pose proof (remove_zero _ _ (proj1 (proj1 H)) (remains _ _ _ _ (proj1 H) i)).
     unfold group in E. lia.
 - intros [L P]. split;[auto|]. intros i I.
   destruct (P i I) as [A B].
   pose proof (give (d*h) h (size d h) (Keep d f i) (Keep d f i) s
      (remains _ _ _ _ L i) A B (Nat.le_refl _) ltac:(auto)) as T.
   destruct e;[exact T|exact (proj1 T)].
Qed.
Lemma find_pos (g:Count) d : 0<sum d g -> exists i,i<d /\ 0<g i.
Proof.
 induction d as [|d IH]; [change (0<0 -> exists i,i<0 /\ 0<g i);lia|].
 rewrite add. intro H. destruct (lt_dec 0 (g d)).
 - exists d;auto.
 - destruct (IH ltac:(lia)) as [u [I U]]. exists u;auto.
Qed.
Theorem assigned e d h s f : leaks e (size d h) d h s 0 f -> owner (size d h) d f.
Proof.
 intros H j J nz.
 pose proof (proj2 (packed _ _ _ _ _ _ H eq_refl) j J) as E.
 assert (A:asN (away whole 0 j)=1).
 { unfold away,whole. destruct (Nat.eqb_spec j 0);[contradiction|reflexivity]. }
 rewrite A in E.
 destruct (find_pos (fun i=>mass d 0 f i j) d ltac:(lia)) as [i [I W]].
 assert (V:Keep d f i j=true).
 { unfold mass,entries,group,away,asN in W. destruct (Keep d f i j);[auto|cbn in W;lia]. }
 exists i. split;[auto|]. split.
 - exact (omitted _ _ _ _ _ _ (proj1 H) J V nz).
 - apply keep_iff;auto.
Qed.
Theorem partition e d h s f i j :
 leaks e (size d h) d h s 0 f -> i<d -> j<size d h ->
 (f i j=false <-> group d 0 f i j=true).
Proof.
 intros H I J. unfold group,away. rewrite andb_true_iff,negb_true_iff,Nat.eqb_neq. split.
 - intro V.
   assert (nz:j<>0).
   { intro Z. subst j. pose proof (proj1 (all_iff d f 0)
     (proj2 (proj2 (proj1 H) 0 (proj1 (proj1 H))) eq_refl) i I). congruence. }
   destruct (assigned _ _ _ _ _ H j J nz) as [t [T [X W]]].
   destruct (Nat.eq_dec t i);[subst|specialize (W i I ltac:(lia));congruence].
   split;[apply keep_iff|];auto.
 - intros [V nz]. exact (omitted _ _ _ _ _ _ (proj1 H) J V nz).
Qed.
Theorem photo_pairs e d h s f i :
 leaks e (size d h) d h s 0 f -> i<d ->
 paired (size d h) (f i) /\ Width (size d h) (f i)+2*h=size d h.
Proof.
 intros H I. split.
 - intros t T. pose proof (partition _ _ _ _ _ _ (2*t+1) H I ltac:(lia)) as X.
   pose proof (partition _ _ _ _ _ _ _ H I T) as Y.
   unfold group,away in X,Y. rewrite (together_forced _ _ _ _ _ i H I t T) in X.
   rewrite !andb_true_iff,!negb_true_iff,!Nat.eqb_neq in X,Y.
   destruct (f i (2*t+1)),(f i (2*t+2));intuition (try congruence;lia).
 - rewrite <-(proj1 (packed _ _ _ _ _ _ H eq_refl) _ I).
   transitivity (Width (size d h) whole);[|apply all_width].
   unfold Width. fold sum. rewrite <-sum_add. apply equal. intros j J.
   pose proof (partition _ _ _ _ _ _ _ H I J) as K.
   destruct (f i j),(group d 0 f i j);try reflexivity;intuition discriminate.
Qed.
