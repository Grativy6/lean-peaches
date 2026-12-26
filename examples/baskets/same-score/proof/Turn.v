Definition PerOrder m t k d h l e (w r:View) x y :=
  Order (S m) r /\ (forall j,j<S m -> w (r j)=j /\ r (w j)=j) /\
  (Survives t k m d r <-> x=true) /\ (Survives h l m e r <-> y=true).

Theorem chosen m t k d h l e w r x y
    (fits:allTests (S m) (fun j => lower (r j) (S m))=true)
    (valid:clockOK (S m) w r=true)
    (old:answer m t k d (Early r)=x) (newer:answer m h l e (Early r)=y) :
    PerOrder m t k d h l e w r x y.
Proof.
  assert (eq:forall j,j<S m -> w (r j)=j /\ r (w j)=j).
  { unfold clockOK,sameN in valid. rewrite allTests_iff in valid.
    intros j lj. specialize (valid j lj). rewrite Bool.andb_true_iff,!Nat.eqb_eq in valid. exact valid. }
  assert (ord:Order (S m) r).
  { split.
    - intros j lj. apply Nat.ltb_lt. exact (proj1 (allTests_iff _ _) fits j lj).
    - intros i j hi hj p. unfold eqN in *. exact (eq_trans (eq_sym (proj1 (eq _ hi)))
        (eq_trans (f_equal w p) (proj1 (eq _ hj)))). }
  subst x y. split;[exact ord|]. split;[exact eq|].
  split;apply SameScore.decision_law;exact ord.
Qed.
