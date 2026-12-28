From Stdlib Require Import List Arith PeanoNat Lia Bool.
Require Import GoodPositions.
Open Scope nat_scope.

Definition fails (f:Reading) xs i :=
  existsb (fun b=>negb (Nat.eqb (f (b+2^i)) (f b))) xs.
Definition misses f B a n := filter (fails f (seq 0 (S B))) (seq a n).
Definition thin f B q := exists N,forall a n,N<=n -> q * length (misses f B a n)<n.
Definition density (f:Reading) :=
  forall xs q,exists N,forall n,N<=n -> q * length (filter (fails f xs) (seq 0 n))<n.

Lemma reading f xs i :
  fails f xs i=true <-> exists x,In x xs /\ f (x+2^i)<>f x.
Proof.
  unfold fails. rewrite existsb_exists. split;intros [x [m h]];exists x;split;auto.
  - apply Bool.negb_true_iff,Nat.eqb_neq in h;assumption.
  - apply Bool.negb_true_iff,Nat.eqb_neq;assumption.
Qed.

Lemma short_window f B m n fail (test:accepts f B m (m/3) fail) (room:n<=m/3) :
    length (misses f B m n)<=length fail.
Proof.
  set (s:=misses f B m n). set (label:=fun i=>2^(i-m)).
  assert (nd:NoDup s) by (apply NoDup_filter,seq_NoDup).
  assert (good:forall i,In i s->m<=i<m+n /\ In (label i) fail).
  { intros i u. apply filter_In in u. destruct u as [lo msg].
    apply in_seq in lo. split;[assumption|].
    destruct (in_dec Nat.eq_dec (label i) fail);[assumption|].
    apply reading in msg. destruct msg as [x [here wrong]].
    apply in_seq in here. exfalso; apply wrong.
    assert (small:label i<2^(m/3)) by (unfold label;apply Nat.pow_lt_mono_r;lia).
    pose proof (test _ small ltac:(assumption) x ltac:(lia)) as ok.
    unfold label in ok. rewrite <-Nat.pow_add_r in ok. replace (m+(i-m)) with i in ok by lia.
    exact ok. }
  rewrite <-(length_map label s). apply NoDup_incl_length.
  - induction nd as [|x l fresh dist ih];[constructor|].
    cbn. constructor.
    + intro h. apply in_map_iff in h. destruct h as [y [eq mem]].
      pose proof (good x (or_introl eq_refl)). pose proof (good y (or_intror mem)).
      unfold label in eq. apply Nat.pow_inj_r in eq;[|lia].
      assert (x=y) by lia. subst y;tauto.
    + apply ih. intros i h; apply good;right;assumption.
  - intros x h. apply in_map_iff in h. destruct h as [i [<- z]]. apply good;assumption.
Qed.

Lemma join f B a n m :
    length (misses f B a (n+m))=length (misses f B a n)+length (misses f B (a+n) m).
Proof. unfold misses. rewrite seq_app,filter_app,length_app. reflexivity. Qed.

Theorem uniform f (h:cover f) B q : thin f B q.
Proof.
  destruct h as [cost [start [exceptions safe]]].
  set (L:=2*q*cost B+1).
  set (A:=start B+4*L).
  assert (pos:0<L) by (unfold L;lia).
  assert (bound:forall a n, 2*q*length (misses f B a n)<=n+2*q*A).
  { intro a. induction n as [n ih] using lt_wf_ind.
    destruct (le_dec n A) as [small|big].
    - pose proof (filter_length_le (fails f (seq 0 (S B))) (seq a n)) as r.
      rewrite length_seq in r. unfold misses. nia.
    - assert (height:start B<=a+(n-L)) by (unfold A in *;lia).
      assert (fit:L<=(a+(n-L))/3).
      { pose proof (Nat.div_mod (a+(n-L)) 3 ltac:(lia)).
        pose proof (Nat.mod_upper_bound (a+(n-L)) 3 ltac:(lia)). unfold A in *;lia. }
      destruct (safe _ _ height) as [le t].
      pose proof (short_window _ _ _ _ _ t fit) as u.
      pose proof (join f B a (n-L) L) as sum.
      replace (n-L+L) with n in sum by (unfold A in *;lia).
      specialize (ih (n-L) ltac:(lia)).
      assert (r:2*q*length (misses f B (a+(n-L)) L)<=2*q*cost B) by nia.
      rewrite sum,Nat.mul_add_distr_l. unfold A,L in *;nia. }
  exists (2*q*A+1). intros a n high. specialize (bound a n). nia.
Qed.

Theorem original f (h:cover f) : density f.
Proof.
  intros xs q. destruct (uniform f h (list_max xs) q) as [N r].
  exists N. intros n lo. specialize (r 0 n lo).
  apply Nat.le_lt_trans with (m:=q*length (misses f (list_max xs) 0 n));[|exact r].
  apply Nat.mul_le_mono_l,NoDup_incl_length.
  - apply NoDup_filter,seq_NoDup.
  - intros i bad. apply filter_In in bad. destruct bad as [m v].
    apply reading in v. destruct v as [x [u w]].
    apply filter_In. split;[auto|apply reading].
    exists x. split;[|auto].
    assert (a:Forall (fun i=>i<=list_max xs) xs) by (apply list_max_le;lia).
    rewrite Forall_forall in a. specialize (a x u). apply in_seq;lia.
Qed.
