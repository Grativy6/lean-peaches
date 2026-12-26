Definition strict m (r:View) :=
  allTests m (fun i => (r i <? m) &&
    allTests m (fun j => negb (sameN (r i) (r j)) || sameN i j)).
Lemma is_order m r (ok:strict m r=true) : Order m r.
Proof.
  unfold strict in ok. rewrite allTests_iff in ok. split.
  - intros i hi. apply Nat.ltb_lt. exact (proj1 (proj1 (Bool.andb_true_iff _ _) (ok i hi))).
  - intros i j hi hj e.
    pose proof (proj2 (proj1 (Bool.andb_true_iff _ _) (ok i hi))) as test.
    rewrite allTests_iff in test. specialize (test j hj). unfold sameN in test.
    unfold eqN in e. rewrite e,Nat.eqb_refl in test.
    apply Nat.eqb_eq. exact test.
Qed.


Definition obey m (x:Menu) (r:View) :=
  allTests m (fun i => allTests m (fun j => negb (x i j) || (r j <? r i))).
Definition meets t k m d (f:Mark) r :=
  allTests m (fun i => Bool.eqb (Trace t k m d r m i) (f i)).
Definition Proposal t k m d f r pairs final :=
  Order m r /\ (pairs=true <-> PassesPairs t k m d f r) /\ (final=true <-> Ends t k m d r f).

Theorem proposal t k m d f x good (cert:Report t k m d f x good) r pairs final
    (order:strict m r=true) (first:obey m x r=pairs) (last:meets t k m d f r=final) :
    Proposal t k m d f r pairs final.
Proof.
  split;[exact (is_order _ _ order)|]. split.
  - rewrite <- first. unfold obey. rewrite allTests_iff. split.
    + intros all i j hi hj needed.
      pose proof (proj1 (allTests_iff _ _) (all i hi) j hj) as hold.
      pose proof (proj2 (proj1 (proj2 cert) i j hi hj) needed) as on.
      cbn beta in hold. rewrite on in hold. apply Nat.ltb_lt. exact hold.
    + intros pass i hi. rewrite allTests_iff. intros j hj.
      destruct (x i j) eqn:u;[|reflexivity].
      exact (proj2 (Nat.ltb_lt _ _) (pass i j hi hj (proj1 (proj1 (proj2 cert) i j hi hj) u))).
  - rewrite <- last. unfold meets. rewrite allTests_iff. split.
    + intros all i hi. apply Bool.eqb_prop. exact (all i hi).
    + intros finish i hi. rewrite (finish i hi). apply Bool.eqb_reflx.
Qed.
