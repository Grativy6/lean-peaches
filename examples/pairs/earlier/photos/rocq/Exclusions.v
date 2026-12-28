From Stdlib Require Import Arith Lia Bool.
Require Import TwoCovers ThreeCovers Tally Sales Cost Pairs Blocks Tight Design.
Definition after (p q:Mask):Mask:=fun j=>p j&&negb (q j).
Definition persists (e:bool) m h s a p:=
 forall q,Width m q<h -> (e=true \/ q a=false) -> Unseen m s (after p q).
Definition resilient e m d h s a f :=
 sole m d a f /\ forall i,i<d -> persists e m h s a (Keep d f i).
Definition feasible e m d h s b :=exists a f,resilient e m d h s a f /\ Limit m d b f.

Lemma find m h p q : Width m q<h -> h<=Width m p ->
 exists j,j<m /\ p j=true /\ q j=false.
Proof.
 revert h. induction m;intros h L G.
 - change (0<h) in L. change (h<=0) in G. lia.
 - rewrite step in L,G.
   destruct (p m) eqn:P,(q m) eqn:Q.
   + cbn [asN] in L,G. destruct (IHm (Width m p) ltac:(lia) ltac:(lia)) as [j [J W]]. exists j;auto.
   + exists m;auto.
   + cbn [asN] in L,G. destruct (IHm h ltac:(lia) ltac:(lia)) as [j [J W]]. exists j;auto.
   + cbn [asN] in L,G. destruct (IHm h ltac:(lia) ltac:(lia)) as [j [J W]]. exists j;auto.
Qed.
Lemma in_after m p q j : Accept m (after p q) j <-> j<m /\ p j=true /\ q j=false.
Proof. unfold Accept,after,onBit,below,both. rewrite andb_true_iff,negb_true_iff;tauto. Qed.

Theorem persists_iff e m h s a p : a<m -> p a=true ->
 (persists e m h s a p <-> protect e m h s a p).
Proof.
 intros A Real. split.
 - intro R. assert (F:safe m h s a p).
   { intros i I. apply Nat.nlt_ge. intro L.
     assert (T:rivals p s a i a=false) by (unfold rivals,other;rewrite Nat.eqb_refl,andb_false_r;auto).
     destruct (R _ L (or_intror T) i I) as [j [k [X [Y N]]]].
     apply in_after in X as [_ [U J]]. apply in_after in Y as [_ [V K]].
     unfold rivals,other in J,K. rewrite U in J. rewrite V in K.
     cbn [andb] in J,K. rewrite negb_false_iff,Nat.eqb_eq in J,K. unfold different in N. congruence. }
   destruct e;[split;[exact F|]|exact F].
   intros i I. apply Nat.nlt_ge. intro L.
   destruct (R _ L (or_introl eq_refl) i I) as [j [k [X [Y N]]]].
   apply in_after in X as [_ [U J]]. apply in_after in Y as [_ [V K]].
   unfold matchesAt,other in J,K. rewrite U in J. rewrite V in K.
   cbn [andb] in J,K. rewrite negb_involutive,Nat.eqb_neq in J,K.
   pose proof (bit_range s a i). pose proof (bit_range s j i). pose proof (bit_range s k i).
   unfold different in N. lia.
 - intros H q L D i I.
   destruct (find _ _ _ _ L (weak _ _ _ _ _ _ H i I)) as [j [J [X Y]]].
   unfold rivals,other in X. rewrite andb_true_iff,negb_true_iff,Nat.eqb_neq in X.
   assert (C:Accept m (after p q) j) by (apply in_after;tauto).
   destruct D as [E|E].
   + subst e. destruct (find _ _ _ _ L (proj2 H i I)) as [k [K [V W]]].
     unfold matchesAt,other in V. rewrite andb_true_iff,negb_involutive,Nat.eqb_eq in V.
     exists j,k. split;[auto|]. split;[apply in_after;tauto|]. unfold different. intuition congruence.
   + exists j,a. split;[auto|]. split;[apply in_after;tauto|exact (proj2 X)].
Qed.

Theorem counts e m d h s a f :
 resilient e m d h s a f <-> leaks e m d h s a f.
Proof.
 split;intros [X Y];split;[auto| |auto|];intros i I;
   [apply (proj1 (persists_iff e m h s a _ (proj1 X) (remains _ _ _ _ X i)))|
    apply (proj2 (persists_iff e m h s a _ (proj1 X) (remains _ _ _ _ X i)))];apply Y;auto.
Qed.
Theorem price e m d h s b : 0<d -> 0<h ->
 (feasible e m d h s b <-> 1+d*(2*h)<=m /\ 1+d*(2*h)<=b+2*h).
Proof.
 intros D H. rewrite <-(sharp e m d h s b D H). split;intros [a [f [L B]]];
  exists a,f;split;[apply counts| |apply counts|];auto.
Qed.
Lemma keep_one e m s a p : persists e m 1 s a p <-> Unseen m s p.
Proof.
 split.
 - intros T i I. assert (E:Width m (fun _=>false)<1).
   { change (sum m (fun _=>0)<1). rewrite const;lia. }
   destruct (T _ E (or_intror eq_refl) i I) as [j [k [X [Y D]]]].
   apply in_after in X. apply in_after in Y. exists j,k. unfold Accept,below,onBit,both;tauto.
 - intros H q L _ i I.
   assert (E:forall j,j<m->q j=false).
   { intro j. assert (B:sum m (entries q)<=sum m (fun _=>0)).
     { rewrite const. change (sum m (entries q)<1) in L;lia. }
     intro J. pose proof (tight m (fun _=>0) (entries q) (fun i _=>Nat.le_0_l _) B j J) as W.
     unfold entries,asN in W. destruct (q j); [lia|auto]. }
   destruct (H i I) as [j [k [[J X] [[K Y] D]]]]. exists j,k. split;[apply in_after|split;[apply in_after|exact D]];auto.
Qed.
Theorem ordinary e m d s : s<2 -> forall f,
 ((exists a,resilient e m d 1 s a f) <-> Breaks m d s f).
Proof.
 intros S f. split.
 - intros [a [[A W] H]]. split.
   + intros i I. apply (proj1 (keep_one e m s a _)). apply H;auto.
   + apply (proj2 (known_law m s S _)). exists a. split;[split;[exact A|exact (proj2 (W a A) eq_refl)]|].
     intros j [J T]. exact (proj1 (W j J) T).
 - intros [H U]. destruct (proj1 (known_law m s S _) U) as [a [[A X] Y]].
   exists a. split.
   + split;[exact A|]. intros j J. split;[intro T;exact (Y j (conj J T))|intros ->;exact X].
   + intros i I. apply (proj2 (keep_one e m s a _)). exact (H i I).
Qed.
