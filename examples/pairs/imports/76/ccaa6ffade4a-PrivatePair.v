From Stdlib Require Import List Arith Bool Lia.
Import ListNotations.

Definition reader := nat->nat->bool->bool.
Definition reads (d:reader) k i a := forall s,d k i (xorb s a)=s.
Definition servesPair d m i j :=
  forall a b,exists k,k<m /\ reads d k i a /\ reads d k j b.
Definition hidden m := exists d,forall i j,i<4 -> j<4 -> i<>j -> servesPair d m i j.
Definition shown m := forall i j,i<4 -> j<4 -> i<>j -> exists d,servesPair d m i j.
Definition covers (t:nat->nat->bool) m i j :=
  forall a b,exists k,k<m /\ t k i=a /\ t k j=b.
Definition decode (t:nat->nat->bool) : reader := fun k i x=>xorb x (t k i).

Lemma uncover d m i j (h:servesPair d m i j) : covers (fun k v=>d k v false) m i j.
Proof.
 intros a b. destruct (h a b) as [k [hk [p q]]]. exists k. split; [auto|].
 specialize (p a). specialize (q b). destruct a,b; auto.
Qed.
Lemma recover t m i j (h:covers t m i j) : servesPair (decode t) m i j.
Proof.
 intros a b. destruct (h a b) as [k [hk [p q]]]. exists k. split; [auto|].
 split; intro s; unfold decode; rewrite ?p,?q; destruct s,a,b; reflexivity.
Qed.

Lemma four t m i j (h:covers t m i j) :
    4<=m /\ (m<=4 -> forall u v,u<m -> v<m -> t u i=t v i -> t u j=t v j -> u=v).
Proof.
 pose (all:=[(false,false);(false,true);(true,false);(true,true)]).
 pose (f:=fun z=>(t z i,t z j)).
 assert (sub:incl all (map f (seq 0 m))).
 { intros [a b] _. destruct (h a b) as [k [p [u v]]].
   apply in_map_iff. exists k. split; [unfold f;congruence|apply in_seq;lia]. }
 assert (nd:NoDup all) by (unfold all; repeat constructor; cbn; intuition discriminate).
 pose proof (NoDup_incl_length nd sub) as lo.
 rewrite length_map,length_seq in lo. cbn in lo. split; [auto|].
 intro hi. assert (len:length (map f (seq 0 m))<=length all).
 { rewrite length_map, length_seq. exact hi. }
 pose proof (NoDup_incl_NoDup nd len sub) as unique.
 intros u v hu hv p q.
 apply (proj1 (NoDup_nth _ (f 0)) unique); try (rewrite length_map,length_seq;assumption).
 rewrite !map_nth,!seq_nth by assumption. cbn. unfold f. congruence.
Qed.

Lemma public_price m : shown m <-> 4<=m.
Proof.
 split.
 - intro h. destruct (h 0 1 (ltac:(lia)) (ltac:(lia)) (ltac:(lia))) as [d s].
   exact (proj1 (four _ _ _ _ (uncover _ _ _ _ s))).
 - intros room i j _ _ ne.
   pose (t:=fun k v=>if v=?i then 2<=?k else (k=?1)||(k=?3)).
   exists (decode t). apply recover. intros a b.
   assert (ji:(j=?i)=false) by (apply Nat.eqb_neq; lia).
   destruct a,b; [exists 3|exists 2|exists 1|exists 0];
     unfold t; rewrite Nat.eqb_refl,ji; split; first [lia|split;reflexivity].
Qed.

Definition five (k x:nat) := (k=?0)||(k=? S x).
Lemma five_works m i j (h:5<=m) (hi:i<4) (hj:j<4) (ne:i<>j) : covers five m i j.
Proof.
 intros a b. destruct a,b.
 - exists 0. split; [lia|auto].
 - exists (S i). split; [lia|]. unfold five. cbn. rewrite Nat.eqb_refl.
   split; [auto|apply Nat.eqb_neq;lia].
 - exists (S j). split; [lia|]. unfold five. cbn. rewrite Nat.eqb_refl.
   split; [apply Nat.eqb_neq;lia|auto].
 - assert (third:exists k,k<4 /\ k<>i /\ k<>j).
   { destruct (Nat.eq_dec i 0),(Nat.eq_dec j 0),(Nat.eq_dec i 1),(Nat.eq_dec j 1);
       first [exists 0;lia|exists 1;lia|exists 2;lia]. }
   destruct third as [k [hk [p q]]]. exists (S k). split; [lia|].
   unfold five. cbn. split; apply Nat.eqb_neq;lia.
Qed.

Lemma five_needed m (h:hidden m) : 5<=m.
Proof.
 destruct h as [d u]. pose (t:=fun k v=>d k v false).
 assert (pair:forall i j,i<4 -> j<4 -> i<>j -> covers t m i j).
 { intros i j a b c. apply uncover. apply u; assumption. }
 pose proof (proj1 (four _ _ _ _ (pair 0 1 (ltac:(lia)) (ltac:(lia)) (ltac:(lia))))) as lo.
 destruct (le_dec 5 m); [assumption|]. assert (hi:m<=4) by lia.
 assert (again:forall i,i<4 -> exists k,0<k /\ k<m /\ t k i=t 0 i).
 { intros i a. assert (other:exists j,j<4 /\ i<>j)
     by (destruct (Nat.eq_dec i 0); [exists 1|exists 0];lia).
   destruct other as [j [b c]].
   destruct (pair i j a b c (t 0 i) (negb (t 0 j))) as [k [hk [p q]]].
   exists k. assert (nz:k<>0) by (intro e;subst;destruct (t 0 j);discriminate). split; [lia|auto]. }
 assert (diff:forall i j,i<4 -> j<4 -> i<>j -> forall a b,
   0<a -> a<m -> t a i=t 0 i -> 0<b -> b<m -> t b j=t 0 j -> a<>b).
 { intros i j p q r a b x y z w u' v e. subst b.
   pose proof (proj2 (four _ _ _ _ (pair i j p q r)) hi a 0 y (ltac:(lia)) z v).
   lia. }
 destruct (again 0 (ltac:(lia))) as [a [xa [ya za]]].
 destruct (again 1 (ltac:(lia))) as [b [xb [yb zb]]].
 destruct (again 2 (ltac:(lia))) as [c [xc [yc zc]]].
 destruct (again 3 (ltac:(lia))) as [e [xe [ye ze]]].
 assert (a<>b) by (eapply (diff 0 1); first [eassumption|lia]).
 assert (a<>c) by (eapply (diff 0 2); first [eassumption|lia]).
 assert (a<>e) by (eapply (diff 0 3); first [eassumption|lia]).
 assert (b<>c) by (eapply (diff 1 2); first [eassumption|lia]).
 assert (b<>e) by (eapply (diff 1 3); first [eassumption|lia]).
 assert (c<>e) by (eapply (diff 2 3); first [eassumption|lia]).
 lia.
Qed.

Lemma private_price m : hidden m <-> 5<=m.
Proof.
 split; [apply five_needed|]. intro room. exists (decode five).
 intros i j a b c. apply recover. apply five_works; auto.
Qed.
