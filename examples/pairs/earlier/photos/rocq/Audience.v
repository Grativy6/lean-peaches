From Stdlib Require Import Arith Lia Bool.
Require Import TwoCovers ThreeCovers Tally Sales Cost Pairs Blocks Tight Design Exclusions.
Definition anyActual m h s (p:Mask) :=
 forall b,b<m -> p b=true -> persists false m h s b p.
Definition part d (f:Album) (u:Mask):Mask :=
 Keep d (fun i j=>negb (u i)||f i j) d.
Definition allProper e m d h s a f :=
 sole m d a f /\ forall u:Mask, (exists i,i<d /\ u i=false) ->
   persists e m h s a (part d f u).
Theorem universal m h s a (p:Mask) : a<m -> p a=true ->
 (persists true m h s a p <-> anyActual m h s p).
Proof.
 intros A X. split.
 - intros H b _ _ q L _. exact (H q L (or_introl eq_refl)).
 - intros H q L _. pose proof (proj1 (persists_iff _ _ _ _ _ _ A X) (H a A X)) as T.
   pose proof (weak _ _ _ _ _ _ T 0 ltac:(lia)). pose proof (apart m p s a 0).
   destruct (find m h p q L ltac:(lia)) as [b [I [U V]]].
   exact (H b I U q L (or_intror V)).
Qed.
Lemma more e m h s a p (q:Mask) : persists e m h s a p ->
 (forall j,j<m -> p j=true -> q j=true) -> persists e m h s a q.
Proof.
 intros H U w L E i I. destruct (H w L E i I) as [j [k [X [Y D]]]].
 apply in_after in X as [J [P A]]. apply in_after in Y as [K [Q B]].
 exists j,k. split;[apply in_after|split;[apply in_after|exact D]];auto.
Qed.
Theorem all_part e m d h s a f :
 resilient e m d h s a f <-> allProper e m d h s a f.
Proof.
 split.
 - intros [S H]. split;[auto|]. intros u [i [I X]]. apply (more _ _ _ _ _ _ _ (H i I)).
   intros j _ T. unfold part. apply all_iff. intros t L.
   destruct (Nat.eq_dec t i) as [Z|Z].
   + subst t;rewrite X;auto.
   + rewrite (proj1 (keep_iff _ _ _ _) T t L Z);apply orb_true_r.
 - intros [S H]. split;[auto|]. intros i I.
   set (u:=fun t=>negb (t=?i)).
   assert (B:exists t,t<d /\ u t=false) by (exists i;unfold u;rewrite Nat.eqb_refl;auto).
   apply (more _ _ _ _ _ _ _ (H u B)).
   intros j _ T. apply keep_iff. intros t L Z.
   pose proof (proj1 (all_iff _ _ _) T t L) as W.
   unfold u in W. rewrite (proj2 (Nat.eqb_neq _ _) Z) in W. exact W.
Qed.
Definition sevenMask:Mask:=fun j=>(j=?0)||(j=?1)||(j=?3)||(j=?4)||(j=?6).
Theorem split_example :
 persists false 7 2 0 0 sevenMask /\ ~persists true 7 2 0 0 sevenMask.
Proof.
 rewrite (persists_iff false 7 2 0 0 sevenMask ltac:(lia) eq_refl),
   (persists_iff true 7 2 0 0 sevenMask ltac:(lia) eq_refl).
 split.
 - intros i I. do 8 (destruct i;[vm_compute;lia|]). lia.
 - intros [_ H]. specialize (H 4 ltac:(lia)). vm_compute in H;lia.
Qed.
