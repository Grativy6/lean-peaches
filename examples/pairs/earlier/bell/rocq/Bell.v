From Stdlib Require Import Arith Lia Bool List.
Import ListNotations.
Record Card:=mk { bit:nat; cut:nat }.
Definition Legal n u:=bit u<2 /\ 1<=cut u<=n.
Definition qty u i:=(bit u+i+(if i <? cut u then 0 else 1)) mod 2.
Definition repair u:=2*((bit u+cut u-1) mod 2).
Definition read n u i:=if i <? n then qty u i else 0.
Inductive Tree:=leaf | ask (i:nat) (l r:Tree).
Fixpoint height (t:Tree):nat :=
 match t with leaf=>0 | ask _ l r=>Nat.max (height l) (height r)+1 end.
Fixpoint logAt n u t :=
 match t with
 | leaf=>0
 | ask i l r=>if read n u i =? 1 then 2*logAt n u r+1 else 2*logAt n u l
 end.
Definition record n t u:=logAt n u t.
Definition Knows n (g:Card->nat) :=
 forall u v, Legal n u -> Legal n v -> g u=g v -> repair u=repair v.
Definition Direct n (g:Card->nat) :=
 forall u v w,g u=g v -> (forall i, i<n -> qty u i=qty v i -> qty u i=qty w i) -> g u=g w.
Ltac par x :=
 let m:=fresh "M" in let w:=fresh "W" in
 pose proof (Nat.div_mod x 2 ltac:(lia)) as m;
 pose proof (Nat.mod_upper_bound x 2 ltac:(lia)) as w.

Lemma binary u i : qty u i<2.
Proof. unfold qty. apply Nat.mod_upper_bound;lia. Qed.
Lemma bit_read n u i : read n u i<2.
Proof. unfold read. destruct (i <? n);[apply binary|lia]. Qed.
Lemma first n u : Legal n u -> read n u 0=bit u.
Proof.
 unfold Legal,read,qty. intro H. destruct (Nat.ltb_spec 0 n),(Nat.ltb_spec 0 (cut u));try lia.
 rewrite Nat.mod_small by lia. lia.
Qed.
Lemma same n i l r u v : logAt n u (ask i l r)=logAt n v (ask i l r) ->
 read n u i=read n v i /\
 (if read n u i=?1 then logAt n u r=logAt n v r else logAt n u l=logAt n v l).
Proof.
 cbn [logAt]. pose proof (bit_read n u i). pose proof (bit_read n v i).
 destruct (Nat.eqb_spec (read n u i) 1),(Nat.eqb_spec (read n v i) 1);lia.
Qed.
Lemma tree_direct n t : Direct n (record n t).
Proof.
 unfold Direct,record. induction t as [|i l L r R];[auto|].
 intros u v w E H. destruct (same _ _ _ _ _ _ E) as [T Q].
 assert (X:read n u i=read n w i).
 { unfold read in *. destruct (Nat.ltb_spec i n);[apply H|];auto. }
 cbn [logAt]. rewrite <-X. destruct (read n u i=?1).
 - rewrite (R u v w Q H);auto.
 - rewrite (L u v w Q H);auto.
Qed.

Definition phase u i := if i <? cut u then bit u else 1-bit u.
Lemma phase_eq u v i : bit u<2 -> bit v<2 ->
 (qty u i=qty v i <-> phase u i=phase v i).
Proof.
 intros A B. unfold qty,phase. destruct (i <? cut u),(i <? cut v);
 match goal with |- ?x mod 2 = ?y mod 2 <-> _=> par x;par y end;lia.
Qed.
Lemma ordered n g (odd:n mod 2=1) (D:Direct n g) (K:Knows n g) u v :
 Legal n u -> Legal n v -> g u=g v -> cut u<=cut v -> u=v.
Proof.
 destruct u as [b p],v as [c q]. intros U V E L.
 unfold Legal in U,V. cbn [bit cut] in U,V,L.
 destruct (Nat.eq_dec b c) as [B|B].
 - subst c. destruct (Nat.eq_dec p q);[congruence|].
   assert (X:g (mk b p)=g (mk b (S p))).
   { apply (D _ _ _ E). intros i I. rewrite !phase_eq by (cbn;lia).
     unfold phase. cbn [bit cut].
     destruct (Nat.ltb_spec i p),(Nat.ltb_spec i q),(Nat.ltb_spec i (S p));lia. }
   pose proof (K (mk b p) (mk b (S p)) U ltac:(unfold Legal;cbn;lia) X) as Z.
   unfold repair in Z. cbn [bit cut] in Z. par (b+p-1). par (b+S p-1). lia.
 - assert (X:g (mk b p)=g (mk b 1)).
   { apply (D _ _ _ E). intros i I. rewrite !phase_eq by (cbn;lia).
     unfold phase. cbn [bit cut].
     destruct (Nat.ltb_spec i p),(Nat.ltb_spec i q),(Nat.ltb_spec i 1);lia. }
   assert (Y:g (mk b p)=g (mk c n)).
   { apply (D _ _ _ E). intros i I. rewrite !phase_eq by (cbn;lia).
     unfold phase. cbn [bit cut].
     destruct (Nat.ltb_spec i p),(Nat.ltb_spec i q),(Nat.ltb_spec i n);lia. }
   pose proof (K (mk b 1) (mk c n) ltac:(unfold Legal;cbn;lia) ltac:(unfold Legal;cbn;lia)
    (eq_trans (eq_sym X) Y)) as Z.
   unfold repair in Z. cbn [bit cut] in Z.
   par (b+1-1). par (c+n-1). par n. lia.
Qed.
Theorem identifies n t : n mod 2=1 -> Knows n (record n t) ->
 forall u v, Legal n u -> Legal n v -> logAt n u t=logAt n v t -> u=v.
Proof.
 intros O K u v U V E. destruct (le_ge_dec (cut u) (cut v)).
 - exact (ordered n _ O (tree_direct n t) K u v U V E l).
 - symmetry. eapply ordered; eauto using tree_direct.
Qed.

Lemma tree_range n t q u : height t<=q -> logAt n u t<2^q.
Proof.
 revert q. induction t as [|i l L r R];intros q D.
 - cbn [logAt]. pose proof (Nat.pow_nonzero 2 q ltac:(lia));lia.
 - cbn [height] in D. destruct q;[lia|]. specialize (L q ltac:(lia)). specialize (R q ltac:(lia)).
   cbn [logAt Nat.pow]. destruct (read n u i=?1);lia.
Qed.

(* The finite prefix counting lemma is reused from Room A's Blind Referee. *)
Lemma pigeon n a (c:nat->nat) : (forall i,i<n->c i<a) ->
 (forall i j,i<j -> j<n -> c i<>c j) -> n<=a.
Proof.
 intros B D.
 assert (one:forall k, k<=n -> NoDup (map c (seq 0 k))).
 { intros k K. induction k.
   - constructor.
   - rewrite seq_S,map_app. cbn. rewrite <-(rev_involutive (map c (seq 0 k) ++ [c k])). apply NoDup_rev. rewrite rev_app_distr. cbn.
     constructor.
     + intro I. apply in_rev in I.
       apply in_map_iff in I as [x [E X]]. apply in_seq in X. exact (D x k ltac:(lia) K E).
     + apply NoDup_rev. apply IHk;lia. }
 assert (sub:incl (map c (seq 0 n)) (seq 0 a)).
 { intros x X. apply in_map_iff in X as [i [<- I]]. apply in_seq in I. apply in_seq.
   specialize (B i ltac:(lia));lia. }
 pose proof (NoDup_incl_length (one n ltac:(lia)) sub) as L.
 rewrite length_map,!length_seq in L. assumption.
Qed.

Definition fromIndex i := mk (i mod 2) (i/2+1).
Lemma index_bound i n : i<2*n -> Legal n (fromIndex i).
Proof. unfold Legal,fromIndex. cbn [bit cut]. par i;lia. Qed.
Lemma index_one i j : fromIndex i=fromIndex j -> i=j.
Proof. intro E. pose proof (f_equal cut E). pose proof (f_equal bit E). unfold fromIndex in *. cbn [bit cut] in *. par i;par j;lia. Qed.
Lemma capacity n t q : n mod 2=1 -> height t<=q -> Knows n (record n t) -> 2*n<=2^q.
Proof.
 intros O D H. apply pigeon with (c:=fun i=>logAt n (fromIndex i) t).
 - intros. apply tree_range;auto.
 - intros i j L J E. pose proof (identifies n t O H _ _ (index_bound i n ltac:(lia)) (index_bound j n J) E).
   apply index_one in H0;lia.
Qed.

Lemma branch n i u b : i<n -> bit u=b -> b<2 ->
 ((read n u i=1 <-> cut u<=i) <-> (b+i) mod 2=0).
Proof.
 intros I E B. unfold read,qty. rewrite (proj2 (Nat.ltb_lt _ _) I),E.
 destruct (Nat.ltb_spec i (cut u));par (b+i);par (b+i+0);par (b+i+1);intuition lia.
Qed.

Lemma search n b q lo hi : b<2 -> hi<=n -> hi<=lo+2^q ->
 exists t,height t<=q /\ forall u v,bit u=b -> bit v=b ->
   lo<cut u<=hi -> lo<cut v<=hi -> logAt n u t=logAt n v t -> u=v.
Proof.
 intros B. revert lo hi. induction q as [|q IH];intros lo hi H L.
 - exists leaf. split;[cbn;lia|].
   intros [x a] [y c]. cbn [bit cut]. cbn in L. intros;f_equal;lia.
 - set (m:=lo+2^q).
   destruct (le_lt_dec hi m) as [Z|Z].
   + destruct (IH lo hi H Z) as [t [D P]]. exists t. split;[lia|auto].
   + rewrite Nat.pow_succ_r' in L.
     destruct (IH lo m ltac:(lia) ltac:(unfold m;lia)) as [l [dl W]].
     destruct (IH m hi H ltac:(unfold m;lia)) as [r [dr T]].
     destruct (Nat.eq_dec ((b+m) mod 2) 0) as [even|odd].
     * exists (ask m r l). split;[cbn [height];lia|].
       intros u v U V X Y E. destruct (same _ _ _ _ _ _ E) as [A P].
       pose proof (proj2 (branch n m u b ltac:(lia) U B) even).
       pose proof (proj2 (branch n m v b ltac:(lia) V B) even).
       destruct (Nat.eqb_spec (read n u m) 1).
       -- apply W;auto;lia.
       -- apply T;auto;lia.
     * exists (ask m l r). split;[cbn [height];lia|].
       intros u v U V X Y E. destruct (same _ _ _ _ _ _ E) as [A P].
       pose proof (branch n m u b ltac:(lia) U B).
       pose proof (branch n m v b ltac:(lia) V B).
       destruct (Nat.eqb_spec (read n u m) 1).
       -- apply T;auto;lia.
       -- apply W;auto;lia.
Qed.
Theorem adaptive_iff n : n mod 2=1 -> forall q,
 ((exists t,height t<=q /\ Knows n (record n t)) <-> 2*n<=2^q).
Proof.
 intros O q. split.
 - intros [t [D H]]. exact (capacity n t q O D H).
 - intro L. destruct q as [|q]; [cbn in L;par n;lia|].
   rewrite Nat.pow_succ_r' in L.
   destruct (search n 0 q 0 n ltac:(lia) ltac:(lia) ltac:(lia)) as [l [dl E]].
   destruct (search n 1 q 0 n ltac:(lia) ltac:(lia) ltac:(lia)) as [r [dr F]].
   exists (ask 0 l r). split;[cbn [height];lia|].
   intros u v U V H. unfold record in H.
   destruct (same _ _ _ _ _ _ H) as [A B].
   rewrite (first n _ U) in A,B. rewrite (first n _ V) in A. unfold Legal in U,V.
   apply f_equal. destruct (Nat.eqb_spec (bit u) 1);[apply F|apply E];auto;lia.
Qed.
