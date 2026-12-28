From Stdlib Require Import Arith Ring Lia.
Require Import Evaluation.
Section Proof.
Context {p:nat} (X:Frame p).
Local Abbreviation A := (src p X).
Local Abbreviation R := (tgt p X).
Local Abbreviation E := (ev p X).
Local Abbreviation Z := (z p X).
Local Abbreviation P := (num R p).
Local Abbreviation T := (power R P).
Local Infix "+@" := (add R) (at level 50).
Local Infix "*@" := (mul R) (at level 40).
Local Infix "-@" := (sub R) (at level 50).
Add Ring target : (laws R).
Add Ring source : (laws A).


Definition twoUnit := unit R (num R 2).
Definition values r d (c:nat->K R) i := T d +@ T r *@ c i.
Definition sees r d (c:nat->K R) t y :=
  exists a b,(forall i,i<r -> E i a +@ values r d c i *@ E i b=zero R) /\
             E r a +@ t *@ E r b=y.
Definition earlier r d n := forall c y,sees r d c (values r d c r) y <-> divides R (T n) y.
Definition positive r d n := forall c y,sees r d c (T d) y <-> divides R (T n) y.
Definition negative r d n := forall c y,sees r d c (neg R (T d)) y <-> divides R (T n) y.

Lemma image r d (c:nat->K R) delta y :
  sees r d c (T d +@ delta) y <-> exists v w,y=T r *@ v +@ delta *@ w.
Proof.
 destruct (interpolate X r 0 (fun j=>if j<?r then c j else zero R)) as [a ha].
 pose (F:=add A (power A (num A p) d) a).
 assert (prior:forall j,j<r -> E j F=values r d c j).
 { intros j h. specialize (ha j ltac:(lia)). rewrite Nat.add_0_l in ha.
   rewrite (proj2 (Nat.ltb_lt _ _) h) in ha.
   unfold F,values. rewrite plus,map_power,ha. auto. }
 assert (last:E r F=T d).
 { specialize (ha r (le_n _)). rewrite Nat.add_0_l in ha.
   rewrite Nat.ltb_irrefl in ha. unfold F. rewrite plus,map_power,ha. ring. }
 split.
 - intros [u [b [z0 eq]]]. pose (g:=add A u (mul A F b)).
   assert (empty:forall j,j<r -> E (0+j) g=zero R).
   { intros j h. change (E j g=zero R). unfold g. rewrite plus,times,prior by assumption.
     apply z0;auto. }
   destruct (vanish X r 0 g empty) as [v hv]. rewrite Nat.add_0_l in hv.
   exists v,(E r b). rewrite <-hv,<-eq. unfold g. rewrite plus,times,last. ring.
 - intros [v [w eq]]. destruct (onto _ X r w) as [b hb].
   destruct (interpolate X r 0 (fun j=>if j<?r then zero R else v)) as [g hg].
   exists (add A g (neg A (mul A F b))),b. split.
   + intros j h. specialize (hg j ltac:(lia)). rewrite Nat.add_0_l in hg.
     rewrite (proj2 (Nat.ltb_lt _ _) h) in hg.
     rewrite plus,minus,times,hg,prior by assumption. ring.
   + specialize (hg r (le_n _)). rewrite Nat.add_0_l in hg.
     rewrite Nat.ltb_irrefl in hg. rewrite plus,minus,times,last,hb,hg,eq. ring.
Qed.

Lemma previous r d : earlier r d r.
Proof.
 intros c y. unfold values. rewrite image. split.
 - intros [v [w h]]. exists (v +@ c r *@ w). rewrite h. ring.
 - intros [v h]. exists v,(zero R). rewrite h. ring.
Qed.
Lemma positive_image r d : positive r d r.
Proof.
 intros c y. replace (T d) with (T d +@ zero R) by ring. rewrite image. split.
 - intros [v [w h]]. exists v. rewrite h. ring.
 - intros [v h]. exists v,(zero R). rewrite h. ring.
Qed.

Lemma factor n m : n<=m -> exists a,T m=T n *@ a.
Proof.
 intro h. induction h as [|j h ih].
 - exists (one R). ring.
 - destruct ih as [a eq]. exists (P *@ a). cbn [power].
   rewrite eq. ring.
Qed.

Lemma tilted r d n (u:K R) (hu:unit R u) :
   forall c y,sees r d c (T d +@ T n *@ u) y <-> divides R (T (Nat.min r n)) y.
Proof.
 intros c y. rewrite image. split.
 - intros [v [w eq]].
   destruct (factor _ _ (Nat.le_min_l r n)) as [a x].
   destruct (factor _ _ (Nat.le_min_r r n)) as [b z1].
   exists (a *@ v +@ b *@ u *@ w). rewrite eq,x,z1. ring.
 - intros [a eq]. destruct (le_dec r n).
   + rewrite Nat.min_l in eq by auto. exists a,(zero R). rewrite eq. ring.
   + rewrite Nat.min_r in eq by lia. destruct hu as [v h].
     exists (zero R),(v *@ a). rewrite eq.
     transitivity (T n *@ (u *@ v) *@ a);[rewrite h|];ring.
Qed.
Lemma negative_image (h:twoUnit) r d : negative r d (Nat.min r d).
Proof.
 intros c y. destruct h as [v hv].
 assert (hu:unit R (neg R (num R 2))).
 { exists (neg R v). transitivity (num R 2 *@ v);[ring|auto]. }
 replace (neg R (T d)) with (T d +@ T d *@ neg R (num R 2)) by (cbn [num];ring).
 exact (tilted r d d _ hu c y).
Qed.
End Proof.

Section AtTwo.
Variable Y:Frame 2.
Local Abbreviation R := (tgt 2 Y).
Add Ring target2 : (laws R).
Lemma binary r d : negative Y r d (Nat.min r (d+1)).
Proof.
 assert (hu:unit R (neg R (one R))).
 { exists (neg R (one R)).
   change (mul R (neg R (one R)) (neg R (one R))=one R).
   ring. }
 pose proof (tilted Y r d (d+1) _ hu) as h.
 replace (d+1) with (S d) in * by lia.
 intros c y. specialize (h c y).
 assert (q:forall a:K R,add R a (mul R (mul R (num R 2) a) (neg R (one R)))=neg R a).
 { intro a. cbn [num]. ring. }
 cbn [power] in h. rewrite q in h. exact h.
Qed.
End AtTwo.
