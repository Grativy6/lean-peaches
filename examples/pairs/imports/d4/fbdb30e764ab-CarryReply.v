From Stdlib Require Import List Arith PeanoNat Bool ZArith Lia.
Require Import PolynomialRows FitWord Cells20 RowCharge Witness20 Panels20 Twenty Feedback.
Require VoteOverlap.
Import ListNotations.
Open Scope nat_scope.
Local Opaque P pass word.

Lemma low t u x y : verify t u=true -> In x (rows u) -> In y (rows u) ->
  steps t x=steps t y -> close 8 x y.
Proof.
  intros V X Y E. unfold verify in V. apply andb_true_iff in V as [_ T].
  unfold unique in T.
  assert (A:forall z,In z (rows u) ->
    In (steps t z,(z mod bits 8)%Z) (map (fun n=>(steps t n,(n mod bits 8)%Z)) (rows u))).
  { intros;rewrite in_map_iff;exists z;easy. }
  rewrite forallb_forall in T. specialize (T _ (A x X)).
  rewrite forallb_forall in T. specialize (T _ (A y Y)).
  unfold tag_ok in T;cbn [fst snd] in T. rewrite E in T.
  apply mod_eq. destruct list_eq_dec;[apply Z.eqb_eq;exact T|contradiction].
Qed.
Theorem usable t u d N : verify t u=true -> 6+u<=d -> directs d N (steps t).
Proof.
  intros V D x y _ _ X Y E.
  pose proof (hits u x (relax _ _ _ D X)) as F.
  pose proof (hits u y (relax _ _ _ D Y)) as G.
  set (k:=rank (6+u)).
  assert (K:8<=k) by (unfold k,rank;lia).
  pose proof (reduce 8 k _ _ K (point k x)) as A. pose proof (reduce 8 k _ _ K (point k y)) as B.
  pose proof (proj1 (proj1 (Bool.andb_true_iff _ _) V)) as R.
  assert (H:close 8 x y).
  { apply (chain _ _ _ _ A). apply (chain _ _ (y mod bits k));[|apply turn;exact B].
    apply (low t u _ _ V F G).
    exact (eq_trans (eq_sym (follows t 0 _ _ R (congruent 7 _ _ A)))
      (eq_trans E (follows t 0 _ _ R (congruent 7 _ _ B)))). }
  unfold target. destruct (Nat.max_spec 8 (d-1)) as [[_ ->]|[_ ->]];[apply (locked _ _ _ X Y H)|exact H].
Qed.

Theorem floor d N (send:Z->list bool) b :
   directs d N send -> (forall n,length (send n)=b) -> 5<=b.
Proof.
  intros G L. destruct (select addresses d N ltac:(intros i I;exact I)) as [f F].
  destruct compact as [D A]. set (g:=fun a=>send (f a)).
  assert (U : NoDup (map g addresses)).
  { apply VoteOverlap.coded;[exact D|].
    intros a c X Y E. pose proof (F _ X) as [I [P T]]. pose proof (F _ Y) as [J [Q R]].
    pose proof (G _ _ I J P Q E) as K.
    pose proof (chain _ _ _ _ (turn _ _ _ T)
      (chain _ _ _ _ (reduce 8 _ _ _ (Nat.le_max_l _ _) K) R)) as V.
    apply mod_eq in V. now rewrite (A a X),(A c Y) in V. }
  assert (B : incl (map g addresses) (all_words b)).
  { intros y H. apply in_map_iff in H as [a [<- _]].
    assert (K:forall s:list bool,In s (all_words (length s))).
    { induction s as [|t s IH];[left;easy|]. cbn [length all_words]. rewrite in_app_iff.
      destruct t;[right|left];now apply in_map. }
    specialize (K (g a)). unfold g in *. rewrite L in K;easy. }
  pose proof (NoDup_incl_length U B) as H. rewrite length_map,supplies in H.
  change (20<=2^b) in H. destruct (le_dec 5 b);[easy|].
  pose proof (Nat.pow_le_mono_r 2 b 4 ltac:(lia) ltac:(lia)) as P.
  change (2^b<=16) in P;lia.
Qed.

Theorem directed d N : 6<=d -> directs d N (steps q5).
Proof. exact (usable _ 0 _ _ (proj1 checked)). Qed.
Theorem one_reply d N : 7<=d -> directs d N (steps wait).
Proof. exact (usable _ 1 _ _ (proj1 (proj2 checked))). Qed.
Theorem two_round d N : 6<=d -> directs d N (steps q6).
Proof. exact (usable _ 0 _ _ (proj2 (proj2 checked))). Qed.
Definition feedback d N b :=
  exists t, length t<=b /\ directs d N (steps t).
Theorem optimum d N b : 6<=d -> (feedback d N b <-> 5<=b).
Proof.
  intro D. split.
  - intros [t [L G]]. pose proof (floor _ _ _ (length t) G (fun n=>short t 0 (word n)));lia.
  - intro B. exists q5. split;[exact B|exact (directed _ _ D)].
Qed.
