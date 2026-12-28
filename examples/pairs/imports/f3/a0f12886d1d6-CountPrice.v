From Stdlib Require Import Arith Bool Lia List PeanoNat Setoid.
Require Import Counted CountSteps.

Definition clash e t r i j :=
  (~available e i t /\ ~available e j t) \/
  exists a b,picks e i t a /\ picks e j t b /\ close (2*r) a b.
Definition wins e t r := ~clash e t r A B /\ ~clash e t r A C /\ ~clash e t r B C.
Definition nearEnd e t := Nat.min t (top e-t).

Lemma complement e t : t<=top e -> forall r i j,
    clash e t r i j -> clash e (top e-t) r i j.
Proof.
 intros le r i j. intros [[u v]|[a [b [p [q d]]]]].
 - left. split; intros [k hit]; pose proof (reflected _ _ _ _ hit (Nat.le_sub_l _ _)) as a;
   replace (top e-(top e-t)) with t in a by lia;
   [apply u|apply v];eexists;exact a.
 - right. exists (e+2-a),(e+2-b). split; [apply reflected;auto|].
   split; [apply reflected;auto|]. unfold close in *. lia.
Qed.
Lemma mirror e t : t<=top e -> forall r,wins e t r <-> wins e (top e-t) r.
Proof.
 intros le r.
 assert (eq:forall i j,clash e t r i j <-> clash e (top e-t) r i j).
 { intros i j. split; [apply complement;auto|]. intro h.
   pose proof (complement _ _ (Nat.le_sub_l _ _) _ _ _ h) as g.
   replace (top e-(top e-t)) with t in g by lia. exact g. }
 unfold wins. rewrite <- !eq. tauto.
Qed.

Lemma collide e t : t<=2*2^e -> forall i j r,
    clash e t r i j <->
    (t=CutMenus.lo (2^e) i /\ t=CutMenus.lo (2^e) j) \/
    (t<>CutMenus.lo (2^e) i /\ t<>CutMenus.lo (2^e) j /\
      close (2*r) (ones (e+2) (source (2^e) i t)) (ones (e+2) (source (2^e) j t))).
Proof.
 intros h i j r. unfold clash,available. setoid_rewrite (lower_read _ _ h).
 split.
 - intros [[u v]|[a [b [[a1 ->] [[b1 ->] d]]]]]; [left|right;auto].
   split; apply Nat.eq_dne; intro ne; [apply u|apply v];eexists;split; first [assumption|reflexivity].
 - intros [[u v]|[u [v d]]].
   + left. split;intros [k [p _]];contradiction.
   + right. do 2 eexists. split; [split;[exact u|reflexivity]|].
     split;[split;[exact v|reflexivity]|exact d].
Qed.

Lemma low e t : 2<=e -> t<=2*2^e -> forall r,
    wins e t r <-> (t=2*2^e /\ 2*r<e) \/ (r=0 /\ 2^e<t /\ t<2*2^e /\ t mod 8=1).
Proof.
 intros he h r. destruct (four_divides e he) as [dvd lo].
 assert (clear:forall i j,t<>CutMenus.lo (2^e) i -> t<>CutMenus.lo (2^e) j ->
   (~clash e t r i j <-> ~close (2*r) (ones (e+2) (source (2^e) i t))
                                      (ones (e+2) (source (2^e) j t)))).
 { intros i j a b. rewrite (collide _ _ h). tauto. }
 assert (middleHit:2^e<t -> t<2*2^e -> wins e t r <-> r=0 /\ t mod 8=1).
 { intros g l. unfold wins. rewrite (clear A B), (clear A C), (clear B C)
     by (unfold CutMenus.lo; lia).
   unfold source. rewrite (proj2 (Nat.ltb_lt _ _) g). apply middle;lia. }
 destruct (Nat.ltb_spec0 (2^e) t) as [gt|le].
 - destruct (Nat.eq_dec t (2*2^e)) as [eq|ne].
   + assert (off:offset t=t).
     { unfold offset. parts (2^e) 4. parts t 4. destruct (Nat.eqb_spec (t mod 4) 0);lia. }
     assert (gone:forall i,t<>CutMenus.lo (2^e) i -> ~clash e t r i C).
     { intros i ni. rewrite (collide _ _ h). intros [[ni1 _]|[_ [ni2 _]]]; [contradiction|exact (ni2 eq)]. }
     assert (gap:~clash e t r A B <-> 2*r<e).
     { rewrite (clear A B) by (unfold CutMenus.lo;lia). unfold source,close.
       rewrite off,(proj2 (Nat.ltb_lt _ _) gt).
       assert (u:ones (e+2) t=1) by (replace t with (2^S e) by (rewrite Nat.pow_succ_r';lia);apply power;lia).
       assert (v:ones (e+2) (t-1)=S e) by
         (replace t with (2^S e) by (rewrite Nat.pow_succ_r';lia);apply before;lia).
       rewrite u,v. lia. }
     unfold wins. rewrite gap. pose proof (gone B ltac:(unfold CutMenus.lo;lia)) as v.
     pose proof (gone A ltac:(unfold CutMenus.lo;lia)) as u.
     split;[intros [j _];left;auto|intros [[_ j]|p];[auto|lia]].
   + rewrite (middleHit gt ltac:(lia)). lia.
 - destruct (Nat.eq_dec t (2^e)) as [eq|ne].
   + assert (same:clash e t r A C).
     { rewrite (collide _ _ h). right. unfold source,CutMenus.lo,offset,close.
       rewrite eq,dvd. cbn [Nat.eqb]. lia. }
     unfold wins. split;[intros [_ [no _]];contradiction|lia].
   + assert (same:clash e t r B C).
     { rewrite (collide _ _ h). right. unfold source,CutMenus.lo,close.
       rewrite (proj2 (Nat.ltb_ge (2^e) t) ltac:(lia)). lia. }
     unfold wins. split;[intros [_ [_ no]];contradiction|lia].
Qed.

Lemma exact_price e t : 2<=e -> t<=top e -> forall r,
   wins e t r <-> (nearEnd e t=2*2^e /\ 2*r<e) \/
    (r=0 /\ 2^e<nearEnd e t /\ nearEnd e t<2*2^e /\ nearEnd e t mod 8=1).
Proof.
 intros he h r. assert (b:nearEnd e t<=2*2^e) by (unfold nearEnd,top;lia).
 rewrite <- (low _ _ he b). unfold nearEnd. destruct (le_dec t (top e-t)).
 - rewrite Nat.min_l by lia. tauto.
 - rewrite Nat.min_r by lia. apply mirror. auto.
Qed.
