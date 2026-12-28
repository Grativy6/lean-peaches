From Stdlib Require Import Arith ZArith Lia List Sorting.Permutation.
Require Import PolynomialRows ExactLists OneRegion WordLifts ForkCases ForkRead ForkReality.
Open Scope nat_scope.

Definition slot t j := j=t \/ 2*j<t.
Definition occupied t j := j<8 /\ seen (input t) 50 (address j).
Lemma roster t j : t<8 -> (occupied t j <-> slot t j).
Proof.
  intro T. unfold occupied,slot. destruct (lt_dec j 8) as [J|J].
  - rewrite positions by lia. tauto.
  - lia.
Qed.
Lemma alias_under t m : 0<m -> m<=t -> 2*(t mod m)<t.
Proof.
  intros M L. pose proof (Nat.div_le_lower_bound t m 1 ltac:(lia) ltac:(lia)).
  pose proof (Nat.mod_upper_bound t m ltac:(lia)).
  pose proof (Nat.div_mod_eq t m). nia.
Qed.
Lemma width_rule t m : 0<m ->
  ((forall i j, slot t i -> slot t j -> i mod m=j mod m -> i=j) <-> t<m).
Proof.
  intro M;split.
  - intro H. destruct (le_dec m t) as [L|L];[|lia].
    specialize (H (t mod m) t (or_intror (alias_under _ _ M L)) (or_introl eq_refl)
      (Nat.Div0.mod_mod t m)).
    pose proof (Nat.mod_upper_bound t m ltac:(lia)). lia.
  - unfold slot. intros L i j X Y E. rewrite !Nat.mod_small in E by lia. exact E.
Qed.
Theorem exact_price t w : t<8 ->
 ((forall i j, occupied t i -> occupied t j -> i mod 2^w=j mod 2^w -> i=j) <-> t<2^w).
Proof.
  intro T. rewrite <- (width_rule t (2^w) ltac:(pose proof (Nat.pow_nonzero 2 w ltac:(lia));lia)).
  split;intros H i j X Y;apply H.
  - apply roster;auto.
  - apply roster;auto.
  - apply (proj1 (roster _ _ T));auto.
  - apply (proj1 (roster _ _ T));auto.
Qed.

Definition roots t l r :=
  exact (input t) A 48 l /\ exact (input t) R 48 r.
Lemma exact_unique k a d m n : exact k a d m -> exact k a d n -> m=n.
Proof.
  intros X Y. destruct (X 50 ltac:(lia)) as [x [D [L P]]].
  destruct (Y 50 ltac:(lia)) as [y [E [H Q]]].
  assert (Permutation x y) by
    (apply NoDup_Permutation;auto;intro z;rewrite <-P,<-Q;reflexivity).
  apply Permutation_length in H0. lia.
Qed.
Theorem actual t l r : t<8 -> (roots t l r <-> l=codeL t /\ r=codeR t).
Proof.
  intro H. destruct (observed t H) as [L R0]. split.
  - intros [V W]. exact (conj (exact_unique _ _ _ _ _ V L) (exact_unique _ _ _ _ _ W R0)).
  - intros [-> ->];split;auto.
Qed.
Theorem exchange_small t u : t<u -> u<8 ->
   ((codeL t=codeR u /\ codeR t=codeL u) <-> t=3 /\ u=4).
Proof.
  intros H T. destruct (classify t) as [x X],(classify u) as [y Y].
  destruct X as [X|[X|[X|X]]];destruct Y as [Y|[Y|[Y|Y]]];lia.
Qed.
