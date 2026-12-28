From Stdlib Require Import Arith ZArith Lia.
Require Import PolynomialRows SplitRows ThreeCorners ScaledRows WordScale MixedTail ForkModel.
Open Scope Z_scope.

Definition above v (f:coeffs) := forall j,(bits v|f j).
Definition tier v m (f:coeffs) := above v f /\ ~(bits (S v)|f m) /\
    forall j,(m<j)%nat -> (bits (S v)|f j).
Definition degree (f:coeffs) m := exists v, tier v m f.
Lemma unique f m n : degree f m -> degree f n -> m=n.
Proof.
  intros [u [P [E R]]] [v [Q [G S0]]].
  assert (u=v).
  { destruct (Nat.lt_trichotomy u v) as [T|[T|T]];[|easy|];exfalso.
    - apply E. exact (lower _ _ _ T (Q m)).
    - apply G. exact (lower _ _ _ T (P n)). }
  subst v. destruct (Nat.lt_trichotomy m n) as [T|[T|T]];[|easy|];exfalso;auto.
Qed.
Lemma transport f g v m : tier v m f -> (forall i,(bits (S v)|g i-f i)) -> tier v m g.
Proof.
  intros [P [N L]] H.
  assert (T:forall i r, (r<=S v)%nat -> (bits r|f i) -> (bits r|g i)).
  { intros i r R X. replace (g i) with (g i-f i+f i) by ring.
    apply Z.divide_add_r;[exact (lower _ _ _ R (H i))|easy]. }
  split;[intros i;apply T;[lia|apply P]|]. split.
  - intro G. apply N. replace (f m) with (g m-(g m-f m)) by ring.
    apply Z.divide_sub_r;[exact G|apply H].
  - intros j J. apply T;auto.
Qed.

Lemma product_low x d v f :
   above v f -> above (height x d+v) (line x d f).
Proof.
  intros P j. unfold line. rewrite concat. apply Z.divide_add_r.
  - apply times_dvd;[apply low_cost|apply P].
  - apply times_dvd;[apply raise_bits,low_height|].
    destruct j;[apply Z.divide_0_r|apply P].
Qed.

Definition carries x d := if Z.eqb (x mod bits d) 0 then 1%nat else O.
Lemma product x d v m f : tier v m f ->
     tier (height x d+v) (m+carries x d) (line x d f).
Proof.
  intros [P [N L]]. split;[apply product_low;exact P|].
  unfold carries. destruct (height_cases x d) as [[T [u U]]|[T X]].
  - set (r:=height x d) in *.
    assert (Q: (x mod bits d =? 0)=false).
    { apply Z.eqb_neq;intro E. apply Z.mod_divide in E;[|apply nonzero].
      apply (lower (S r) d _ T) in E. rewrite twice,U in E.
      destruct E as [w W]. assert (1+2*u=w*2).
      { apply (proj1 (Z.mul_cancel_l _ _ (bits r) (nonzero _))). rewrite W;ring. }
      lia. }
    rewrite Q,Nat.add_0_r.
    assert (Y:forall j,(bits (S (r+v))|bits d*prev f j)).
    { intro j. rewrite <-Nat.add_succ_l,concat. apply times_dvd;[apply raise_bits;lia|].
      destruct j;[apply Z.divide_0_r|apply P]. }
    split.
    + intro A. unfold line in A. pose proof (Z.divide_sub_r _ _ _ A (Y m)) as H.
      rewrite Z.add_simpl_r in H. replace (S (r+v)) with (r+S v)%nat in H by lia.
      rewrite concat,U,<-Z.mul_assoc,Z.mul_divide_cancel_l in H by apply nonzero.
      apply N. apply (discard (S v) u). now rewrite (Z.add_comm (2*u)).
    + intros j J. unfold line;apply Z.divide_add_r;[|apply Y].
      rewrite <-Nat.add_succ_r,concat. apply times_dvd;[apply low_cost|apply L;auto].
  - rewrite T. assert (Q: x mod bits d=0) by (apply Z.mod_divide;[apply nonzero|exact X]).
    rewrite Q,Z.eqb_refl,Nat.add_1_r. split.
    + intro A. unfold line in A.
      assert (H:(bits (S (d+v))|x*f (S m))).
      { rewrite <-Nat.add_succ_r,concat;apply times_dvd;[exact X|apply L;lia]. }
      pose proof (Z.divide_sub_r _ _ _ A H) as E.
      replace (x*f (S m)+bits d*prev f (S m)-x*f (S m)) with (bits d*f m)
        in E by (cbn [prev];ring).
      rewrite <-Nat.add_succ_r,concat,Z.mul_divide_cancel_l in E by apply nonzero. tauto.
    + intros [|j] J;[lia|]. unfold line. cbn [prev].
      rewrite <-Nat.add_succ_r,concat. apply Z.divide_add_r;apply times_dvd;auto;
        try apply Z.divide_refl;apply L;lia.
Qed.
