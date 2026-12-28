(* Support over ordinary natural rows above every lower cutoff. *)
From Stdlib Require Import ZArith Arith List Lia.
Require Import PolynomialRows SplitRows AffineRows OddSteps Suffixes PlanTree14 PlanTree46.
Require RowScale.
Import ListNotations.
Open Scope nat_scope.

Fixpoint at_width (l d:nat) (t:tree) : nat :=
  match t with
  | flat e=>if d<=?e then 2^l else 0
  | live e=>2^(l-(d-e))
  | fork u v=>merge l (at_width (Nat.pred l) d u) (at_width (Nat.pred l) d v)
  end.

Lemma flat_size w e d l f : flat_at (w+e) f ->
   tally f (w+d) l (if d<=?e then 2^l else 0).
Proof.
  intro P. destruct (d<=?e) eqn:E.
  - apply Nat.leb_le in E. apply full. intro x. apply (lower _ (w+e));[lia|].
    destruct (P x) as [j J]. rewrite J. apply Z.divide_factor_l.
  - apply Nat.leb_gt in E. eapply vanish;[exact P|lia].
Qed.
Lemma live_size w e d l f : live_at (w+e) f ->
   tally f (w+d) l (2^(l-(d-e))).
Proof.
  intro P. destruct (le_dec d e).
  - replace (l-(d-e)) with l by lia. apply full. intro x.
    apply (lower _ (w+e));[lia|now apply full_live].
  - pose proof (many l (d-e) _ _ P) as H. now replace (d-e+(w+e)) with (w+d) in H by lia.
Qed.

Lemma evaluate w p d t : forall q r l,
   fits w p r q t=true -> tally (value q) (w+d) l (at_width l d t).
Proof.
  induction t as [e|e|u L v R];intros q r l T;cbn [at_width].
  - destruct q as [|a q];[discriminate|]. cbn [fits] in T.
    apply Bool.andb_true_iff in T. destruct T as [A B].
    apply flat_size. now apply flat_value.
  - destruct q as [|a [|c q]];try discriminate. cbn [fits] in T.
    rewrite !Bool.andb_true_iff in T. destruct T as [[[_ A] B] C].
    apply live_size. now apply live_value.
  - cbn [fits] in T. apply Bool.andb_true_iff in T. destruct T as [A B].
    apply join_both.
    + eapply tally_ext;[|exact (L _ _ _ A)].
      intro x. unfold side. symmetry;exact (twin_value false q x).
    + eapply tally_ext;[|exact (R _ _ _ B)].
      intro x. unfold side. symmetry;exact (twin_value true q x).
Qed.

Definition positions k l d n c :=
   size l (fun i=> n<=i /\ Nat.divide (2^d) (RowScale.ways i k)) c.

Lemma transfer k w i d : (exists v,fact k=(bits w*(2*v+1))%Z) ->
   ((bits (w+d)|poly k (Z.of_nat i))%Z <-> Nat.divide (2^d) (RowScale.ways i k)).
Proof.
  intros [v V]. rewrite poly_eq,V,concat.
  split.
  - intros [t T]. assert (R:(bits d|Z.of_nat (RowScale.ways i k))%Z).
    { apply (discard _ v). exists t. apply (proj1 (Z.mul_cancel_l _ _ (bits w) (nonzero w))).
      rewrite Z.mul_assoc,T. ring. }
    destruct R as [y Y]. assert (0<=y)%Z by (pose proof (positive d);nia).
    exists (Z.to_nat y). apply Nat2Z.inj. rewrite Nat2Z.inj_mul,Z2Nat.id,Nat2Z.inj_pow by lia.
    exact Y.
  - intro D. apply cast_div in D. rewrite Nat2Z.inj_pow in D.
    change (bits d|Z.of_nat (RowScale.ways i k))%Z in D.
    destruct D as [t ->]. exists (t*(2*v+1))%Z. ring.
Qed.

Theorem exact_total k w p t :
   verify k w p t=true -> (exists v,fact k=(bits w*(2*v+1))%Z) ->
   forall l d n c,positions k l d n c <-> at_width l d t=c.
Proof.
  intros T F l d n c.
  pose proof (evaluate w p d t _ 0 l T n) as R.
  assert (S:positions k l d n (at_width l d t)).
  { unfold positions. apply (change_pred _ _ _ R).
    intro i. unfold keep. rewrite (proj2 (value_pair k _)),(transfer k w i d F). reflexivity. }
  split;[intro H;exact (unique _ _ _ _ S H)|intro E;now rewrite <-E].
Qed.

Theorem row14 l d n c : positions 14 l d n c <-> at_width l d plan14=c.
Proof. apply (exact_total _ _ _ _ checked14). exists ((fact 14/bits 11)/2)%Z;vm_compute;reflexivity. Qed.
Theorem row46 l d n c : positions 46 l d n c <-> at_width l d plan46=c.
Proof. apply (exact_total _ _ _ _ checked46). exists ((fact 46/bits 42)/2)%Z;vm_compute;reflexivity. Qed.

(* More digits cannot merge distinct suffixes. A stronger reading cannot
   invent a new suffix. Live cells give a floor at every depth. *)
Fixpoint permanent (l:nat) (t:tree) : nat :=
  match t with
  | flat _=>0
  | live _=>1
  | fork u v=>merge l (permanent (Nat.pred l) u) (permanent (Nat.pred l) v)
  end.
Lemma merge_le l r a b c d : l<=r -> a<=c -> b<=d -> merge l a b <= merge r c d.
Proof. destruct l,r;unfold merge;lia. Qed.
Lemma fewer t l i j : i<=j -> at_width l j t<=at_width l i t.
Proof.
  revert l. induction t as [e|e|s U t V];intros l E;cbn [at_width].
  - destruct (i<=?e) eqn:A,(j<=?e) eqn:B;try lia.
    apply Nat.leb_le in B. apply Nat.leb_gt in A. lia.
  - apply Nat.pow_le_mono_r;lia.
  - apply merge_le;auto.
Qed.
Lemma larger_floor t l r : l<=r -> permanent l t<=permanent r t.
Proof.
  revert l r. induction t as [e|e|s U t V];intros l r E;cbn [permanent];[lia|lia|].
  apply merge_le;[lia|apply U|apply V];lia.
Qed.
Lemma floor_bound t l d : permanent l t<=at_width l d t.
Proof.
  revert l. induction t as [e|e|s U t V];intro l;cbn [permanent at_width].
  - lia.
  - pose proof (Nat.pow_nonzero 2 (l-(d-e)) ltac:(lia)). lia.
  - apply merge_le;auto.
Qed.

Definition forever t l d c := forall j, at_width l (d+j) t=c.
Lemma wide t lo c l d : permanent lo t=c -> lo<=l ->
  (at_width l d t=c <-> forever t l d c).
Proof.
  intros E L. split.
  - intros T j. pose proof (larger_floor t _ _ L).
    pose proof (floor_bound t l (d+j)).
    pose proof (fewer t l d (d+j) ltac:(lia)). lia.
  - intro T. specialize (T 0). now rewrite Nat.add_0_r in T.
Qed.

Lemma always t l d c : forever t l d c -> at_width l d t=c.
Proof. intro H. specialize (H 0). now rewrite Nat.add_0_r in H. Qed.
Lemma narrow t l d c L D :
  (forallb (fun i=>Nat.ltb (at_width i D t) c) (seq 0 L) = true) ->
  l<L -> ~forever t l d c.
Proof.
  rewrite forallb_forall. intros J A H.
  specialize (J l ltac:(apply in_seq;lia)). apply Nat.ltb_lt in J.
  pose proof (fewer t l D (d+D) ltac:(lia)).
  specialize (H D);lia.
Qed.

Definition illusion14 l d := l=4 /\ 3<=d<=11.
Definition illusion46 l d := (l=6 /\ d=5) \/ (l=7 /\ (d=9 \/ d=10)).
Definition short14 l d := ((l=?4) && (3<=?d) && (d<=?11))%bool.
Definition short46 l d := (((l=?6) && (d=?5)) || ((l=?7) && ((d=?9) || (d=?10))))%bool.

Definition sample t c L D (test:nat->nat->bool) :=
  forallb (fun i=>forallb (fun j=>Bool.eqb (at_width i j t=?c) (test i j))
    (seq 0 D)) (seq 0 L).
Definition cap t c L D := forallb (fun i=>Nat.ltb (at_width i D t) c) (seq 0 L).
Lemma small t c L D test : sample t c L D test=true -> cap t c L D=true ->
  (forall l d,test l d=true -> d<D) ->
  forall l d,l<L -> (at_width l d t=c <-> test l d=true).
Proof.
  unfold sample,cap. rewrite !forallb_forall. intros A B C l d X.
  specialize (A l ltac:(apply in_seq;lia)). rewrite forallb_forall in A.
  specialize (B l ltac:(apply in_seq;lia)). apply Nat.ltb_lt in B.
  destruct (lt_dec d D) as [Y|Y].
  - specialize (A d ltac:(apply in_seq;lia)). apply (proj1 (Bool.eqb_true_iff _ _)) in A.
    now rewrite <-Nat.eqb_eq,A.
  - pose proof (fewer t l D d ltac:(lia)). specialize (C l d). split;intro;[lia|exfalso;auto].
Qed.

Lemma bound14 : cap plan14 12 5 12=true.
Proof. vm_compute. reflexivity. Qed.
Lemma bound46 : cap plan46 44 9 11=true.
Proof. vm_compute. reflexivity. Qed.
Lemma brief14 : sample plan14 12 5 12 short14=true.
Proof. vm_compute. reflexivity. Qed.
Lemma brief46 : sample plan46 44 9 11 short46=true.
Proof. vm_compute. reflexivity. Qed.
Lemma clean14 : permanent 5 plan14=12.
Proof. vm_compute. reflexivity. Qed.
Lemma clean46 : permanent 9 plan46=44.
Proof. vm_compute. reflexivity. Qed.

Lemma check14 l d : short14 l d=true <-> illusion14 l d.
Proof.
  unfold short14,illusion14. rewrite !Bool.andb_true_iff,Nat.eqb_eq,!Nat.leb_le. tauto.
Qed.
Lemma check46 l d : short46 l d=true <-> illusion46 l d.
Proof.
  unfold short46,illusion46.
  rewrite !Bool.orb_true_iff,!Bool.andb_true_iff,Bool.orb_true_iff,!Nat.eqb_eq. tauto.
Qed.

Theorem cases14 l d : at_width l d plan14=12 <->
    forever plan14 l d 12 \/ illusion14 l d.
Proof.
  destruct (le_dec 5 l) as [H|H].
  - rewrite (wide _ 5 _ _ _ clean14 H). unfold illusion14. intuition lia.
  - assert (A:~forever plan14 l d 12) by (apply (narrow _ _ _ _ 5 12 bound14);lia).
    assert (P:forall i j,short14 i j=true -> j<12)
      by (intros i j J;apply check14 in J;unfold illusion14 in J;lia).
    rewrite (small _ _ _ _ _ brief14 bound14 P l d ltac:(lia)),check14. tauto.
Qed.
Theorem cases46 l d : at_width l d plan46=44 <->
    forever plan46 l d 44 \/ illusion46 l d.
Proof.
  destruct (le_dec 9 l) as [H|H].
  - rewrite (wide _ 9 _ _ _ clean46 H). unfold illusion46. intuition lia.
  - assert (A:~forever plan46 l d 44) by (apply (narrow _ _ _ _ 9 11 bound46);lia).
    assert (P:forall i j,short46 i j=true -> j<11)
      by (intros i j J;apply check46 in J;unfold illusion46 in J;lia).
    rewrite (small _ _ _ _ _ brief46 bound46 P l d ltac:(lia)),check46. tauto.
Qed.
