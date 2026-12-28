From Stdlib Require Import List Arith Lia ZArith.
Require Import PolynomialRows FourSites StripeCell CleanList ManyRows SortEnds.
Import ListNotations.
Open Scope nat_scope.

Definition start_index c a :=
  if a mod step c <=? origin c then a/step c else S (a/step c).
Lemma align c a : origin c<step c ->
   a<=row c (start_index c a)<a+step c.
Proof.
  intro O0. unfold row,start_index.
  pose proof (step_pos c) as P.
  pose proof (Nat.div_mod_eq a (step c)) as E.
  pose proof (Nat.mod_upper_bound a (step c) ltac:(lia)) as V.
  destruct (Nat.leb_spec (a mod step c) (origin c));nia.
Qed.

Definition pick a n c := map (row c) (seq (start_index c a) (n/step c)).
Definition usable u := (0 <= word (label u) < bits (width (label u)))%Z /\
  forall k,fits (label u) k -> shortage k.
Lemma originals us : forallb check us=true -> Forall usable us.
Proof.
  rewrite forallb_forall,Forall_forall. intros H u E. specialize (H u E).
  split;[pose proof (small _ H);lia|intros k K;exact (reading k u K H)].
Qed.
Lemma pick_ok a n u k : usable u -> In k (pick a n (label u)) ->
    a<=k<a+n /\ fits (label u) k.
Proof.
  intros T N. apply in_map_iff in N as [i [<- I]]. apply in_seq in I.
  destruct T as [T _]. set (c:=label u) in *.
  assert (P0:Z.of_nat (step c)=bits (width c)) by
    (unfold step;rewrite Nat2Z.inj_pow;reflexivity).
  assert (L:origin c<step c) by (unfold origin;lia).
  assert (B:Z.of_nat (origin c)=word c) by (unfold origin;lia).
  split.
  - pose proof (align c a L) as P.
    pose proof (Nat.div_mod_eq n (step c)) as E. pose proof (step_pos c) as S0.
    pose proof (Nat.mul_le_mono_r _ _ (step c) (proj1 I)) as A.
    pose proof (Nat.mul_le_mono_r _ _ (step c) (proj2 I)) as F.
    unfold row in *. nia.
  - rewrite reading_of. unfold row,step in *.
    rewrite Nat.Div0.mod_add,Nat.mod_small by assumption. exact B.
Qed.
Lemma pick_distinct a n c : NoDup (pick a n c).
Proof.
  apply NoDup_map_NoDup_ForallPairs;[|apply seq_NoDup].
  unfold row. pose proof (step_pos c). intros x y _ _ E. nia.
Qed.

Definition list_at a n (us:list Fact) := flat_map (fun u=>pick a n (label u)) us.
Definition valid a n (xs:list nat) :=
  NoDup xs /\ forall k,In k xs -> a<=k<a+n /\ shortage k.
Theorem distinct_at a n e us p : Forall usable us -> in_order e p us=true ->
    valid a n (list_at a n us).
Proof.
  unfold list_at. revert p. induction us as [|u us IH];intros p C H.
  - split;[constructor|easy].
  - apply Forall_cons_iff in C as [T R].
    cbn [in_order] in H. rewrite !Bool.andb_true_iff,Nat.leb_le,Z.leb_le in H.
    destruct H as [[L B] V].
    split.
    + apply NoDup_app;[apply pick_distinct|apply (proj1 (IH _ R V))|].
      intros k X Y. apply in_flat_map in Y as [v [M N]].
      rewrite Forall_forall in R.
      pose proof (proj2 (pick_ok _ _ _ _ T X)) as P.
      pose proof (proj2 (pick_ok _ _ v _ (R v M) N)) as Q.
      pose proof (place e u k L P) as D.
      pose proof (later e us _ _ V v M Q). unfold finish in D;lia.
    + intros k K. apply in_flat_map in K as [v [M N]].
      assert (F:usable v) by
        (destruct M as [<-|M];[easy|rewrite Forall_forall in R;auto]).
      destruct (pick_ok _ _ _ _ F N) as [A P]. split;[exact A|apply (proj2 F _ P)].
Qed.

Lemma one_word n e c : width c<=e ->
   n/2^e * 2^(e-width c) <= n/step c /\
   n * 2^(e-width c) <= 2^e*(n/step c+1).
Proof.
  intro W. pose proof (step_pos c) as P.
  pose proof (Nat.div_mod_eq n (step c)) as C.
  pose proof (Nat.mod_upper_bound n (step c) ltac:(lia)) as D.
  pose proof (Nat.div_mod_eq n (2^e)) as X.
  assert (S0:2^e=2^(e-width c)*step c).
  { unfold step;rewrite <-Nat.pow_add_r,Nat.sub_add;auto. }
  split.
  - apply Nat.div_le_lower_bound;[lia|].
    replace (step c*(n/2^e*2^(e-width c))) with ((2^(e-width c)*step c)*(n/2^e)) by ring.
    rewrite <-S0;lia.
  - transitivity ((step c*(n/step c+1))*2^(e-width c)).
    + apply Nat.mul_le_mono_r. nia.
    + rewrite S0. apply Nat.eq_le_incl;ring.
Qed.

Theorem count_at a n e us p : in_order e p us=true ->
    n/2^e * value e us <= length (list_at a n us) /\
    n*value e us <= 2^e*(length (list_at a n us)+length us).
Proof.
  unfold list_at. revert p. induction us as [|u us I];intros p H.
  - cbn [length flat_map value];lia.
  - cbn [in_order] in H. rewrite !Bool.andb_true_iff,Nat.leb_le in H.
    destruct H as [[W _] L]. destruct (I _ L) as [P Q].
    destruct (one_word n e _ W) as [X Y].
    cbn [flat_map value length]. rewrite length_app.
    assert (Y0:length (pick a n (label u))=n/step (label u)) by (unfold pick;now rewrite length_map,length_seq).
    rewrite Y0.
    split.
    + rewrite Nat.mul_add_distr_l. lia.
    + rewrite Nat.mul_add_distr_l.
      rewrite Nat.mul_add_distr_l in Q. rewrite Nat.mul_add_distr_l in Y. nia.
Qed.
