From Stdlib Require Import Arith Bool Lia.
Require Import Draw Capacity.
Definition width n h := if 2*h<=?n then h else n.
Definition small n m (c:Code) := forall i,i<n -> c i<m.
Definition charge n h := (n-1)/width n h+1.
Definition offer n k t m := exists c,small n m c /\ vote n k t c.
Fixpoint last (c:Code) u n :=
 match n with 0=>0 | S j=>if c j=?u then j else last c u j end.

Lemma anchor c u n i : i<n -> c i=u ->
 i<=last c u n /\ last c u n<n /\ c (last c u n)=u.
Proof.
 induction n as [|n IH];intros I E;[lia|].
 cbn [last]. destruct (Nat.eqb_spec (c n) u) as [A|B].
 - repeat split;auto;lia.
 - assert (i<>n) by congruence. specialize (IH ltac:(lia) E). lia.
Qed.
Definition offset n h a i :=
 if 2*h<=?n then if a-i<?h then a-i else a-i-(n-h) else i.
Definition slot n h (c:Code) i := offset n h (last c (c i) n) i.
Definition packed n h (c:Code) i := c i*width n h+slot n h c i.
Lemma slot_lt n h c i : 0<h -> i<n -> slot n h c i<width n h.
Proof.
 intros P I. pose proof (anchor c (c i) n i I eq_refl).
 unfold slot,offset,width. destruct (Nat.leb_spec (2*h) n); [destruct (Nat.ltb_spec (last c (c i) n-i) h)|];lia.
Qed.
Lemma slot_ne n h c i j : tight n h c -> i<j -> j<n -> c i=c j ->
 slot n h c i<>slot n h c j.
Proof.
 intros D L J E. pose proof (anchor c (c j) n j J eq_refl) as [W [U X]].
 pose proof (D i j L J E).
 pose proof (D i (last c (c j) n) ltac:(lia) U (eq_trans E (eq_sym X))).
 unfold slot,offset. rewrite E. destruct (Nat.leb_spec (2*h) n);
  [destruct (Nat.ltb_spec (last c (c j) n-i) h),(Nat.ltb_spec (last c (c j) n-j) h)|];lia.
Qed.
Lemma increment n h c i j : slot n h c i<width n h -> c i<c j ->
 packed n h c i<packed n h c j.
Proof.
 intros U L. pose proof (Nat.mul_le_mono_r _ _ (width n h) L) as P.
 rewrite Nat.mul_succ_l in P. unfold packed. lia.
Qed.
Lemma inject n h c i j : 0<h -> tight n h c -> i<j -> j<n ->
 packed n h c i<>packed n h c j.
Proof.
 intros P D L J. destruct (Nat.lt_trichotomy (c i) (c j)) as [T|[T|T]].
 - pose proof (increment n h c i j (slot_lt n h c i P ltac:(lia)) T);lia.
 - pose proof (slot_ne _ _ _ _ _ D L J T). unfold packed. rewrite T. lia.
 - pose proof (increment n h c j i (slot_lt n h c j P J) T);lia.
Qed.
Lemma lower n h c m : 0<n -> 0<h -> tight n h c -> small n m c -> n<=m*width n h.
Proof.
 intros N H G F.
 assert (B:forall i, i<n -> packed n h c i<m*width n h).
 { intros i I. pose proof (Nat.mul_le_mono_r _ _ (width n h) (F i I)) as L.
   rewrite Nat.mul_succ_l in L. pose proof (slot_lt n h c i H I). unfold packed; lia. }
 pose proof (capacity n n _ _ ltac:(lia) B (fun i j l r e=>False_rect _ (inject n h c i j H G l r e))) as U.
 rewrite Nat.div_same,Nat.mul_1_r in U by lia. assumption.
Qed.
Lemma wide n h : 0<n -> 0<h -> 0<width n h.
Proof. intros. unfold width;destruct (Nat.leb_spec (2*h) n);lia. Qed.
Lemma consecutive n h : 0<n -> 0<h -> tight n h (fun i=>i/width n h).
Proof.
 intros N H i j I J E. pose proof (wide n h N H).
 pose proof (Nat.div_mod i (width n h) ltac:(lia)) as L.
 pose proof (Nat.div_mod j (width n h) ltac:(lia)) as R.
 pose proof (Nat.mod_upper_bound j (width n h) ltac:(lia)).
 rewrite E in L. assert (j<i+width n h) by lia.
 unfold width in *. destruct (Nat.leb_spec (2*h) n);lia.
Qed.
Theorem vote_price n k t m : k+t<n -> 0<k ->
 (offer n k t m <-> n<=m*width n (n-(k+t))).
Proof.
 intros R K. split.
 - intros [c [B S]]. apply (vote_iff _ _ _ _ R K) in S. eapply lower;eauto;lia.
 - intro E. exists (fun i=>i/width n (n-(k+t))). split.
   + intros i I. apply Nat.Div0.div_lt_upper_bound. rewrite Nat.mul_comm;lia.
   + apply (vote_iff _ _ _ _ R K). apply consecutive;lia.
Qed.
Theorem vote_min n k t m : k+t<n -> 0<k ->
 (offer n k t m <-> charge n (n-(k+t))<=m).
Proof.
 intros R K. rewrite (vote_price _ _ _ _ R K).
 pose proof (wide n (n-(k+t)) ltac:(lia) ltac:(lia)) as W.
 unfold charge. split.
 - intro E. pose proof (Nat.Div0.div_lt_upper_bound (n-1) (width n (n-(k+t))) m
    ltac:(rewrite Nat.mul_comm;lia)). lia.
 - intro E. set (d:=width n (n-(k+t))) in *.
   pose proof (Nat.div_mod (n-1) d ltac:(lia)).
   pose proof (Nat.mod_upper_bound (n-1) d ltac:(lia)).
   pose proof (Nat.mul_le_mono_l _ _ d E) as M. rewrite Nat.mul_add_distr_l,Nat.mul_1_r in M.
   rewrite Nat.mul_comm;lia.
Qed.
