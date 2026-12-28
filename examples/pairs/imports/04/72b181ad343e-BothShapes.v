(* In the second family the adjustable path joins role Side (vertex 3)
   to the final vertex (2). The switch joins vertex 0 to vertex 2. *)
From Stdlib Require Import Arith Bool List Lia.
Require Import Readers Neighbour Names VisibleRows SevenRoles Places TwoPatterns Realize
               BuildPair LocalTest StaticFace.
Import ListNotations.
Definition distance i :=
  match i with Eye=>3|Arm|Side=>2|Bend|Join|End2=>1|End1=>0 end.
Definition way k (x:labelset k) :=
  match x with
  | inl r=>distance r
  | inr i=>3+Nat.min (num i) (k-num i)
  end.
Lemma outer k b i (v:ix (S k)) : attached B b i v=true ->
   way k (lane v)<=S (distance i) /\ distance i<=S (way k (lane v)).
Proof.
  intro H;apply attach_iff in H. destruct H as [[-> W]|[Y W]].
  - cbn [way lane distance entry];lia.
  - destruct b;cbn [exits In] in Y;destruct Y as [<-|Y];try contradiction;
      try (destruct Y as [<-|[]]);cbn [way lane distance];lia.
Qed.
Lemma one_step_B k b x y : net k B b x y=true -> way k y<=S (way k x).
Proof.
  destruct x as [i|m],y as [j|n].
  - destruct i,j;cbn [net fixed way distance];intros;try discriminate;lia.
  - intro A0;exact (proj1 (outer k b i n A0)).
  - intro A0;exact (proj2 (outer k b j m A0)).
  - cbn [net way];unfold consecutive;rewrite orb_true_iff,!Nat.eqb_eq;lia.
Qed.
Definition go (i:role) :=
  match i with Eye=>Side|Arm=>Bend|Side=>Join|_=>End1 end.
Lemma descent_B k b (i:ix (S k)) :
   exists y,net k B b y (lane i)=true /\ way k y<way k (lane i).
Proof.
  pose proof (inside i) as P.
  destruct (Nat.eq_dec (num i) 0) as [E|E].
  - exists (room k Side);split;[apply attach_iff;left;easy|cbn [room way lane distance];lia].
  - destruct (Nat.eq_dec (num i) k) as [F|F].
    + exists (room k Arm);split.
      * apply attach_iff;right. split;[destruct b;cbn;auto|exact F].
      * cbn [room way lane distance];lia.
    + destruct (le_lt_dec (num i) (k-num i)).
      * destruct (path_before _ _ E) as [j J]. exists (lane j);split.
        -- apply orb_true_iff;left;apply Nat.eqb_eq;lia.
        -- cbn [way lane];lia.
      * destruct (path_after _ _ F) as [j J]. exists (lane j);split.
        -- apply orb_true_iff;right;apply Nat.eqb_eq;lia.
        -- cbn [way lane];lia.
Qed.
Lemma view_B k b : sight (house k) (net k B b) (room k End1) (way k).
Proof.
  split;[reflexivity|]. split;[apply one_step_B|].
  intros [i|j] H;[|apply descent_B]. exists (room k (go i)).
  destruct i;try contradiction;split;cbn [go room way net fixed distance];try reflexivity;lia.
Qed.
Lemma same_B k x y : way k x<=2 -> net k B false x y=net k B true x y.
Proof.
  destruct x as [i|v],y as [j|w];cbn [way net];try (intros;lia).
  - now destruct i,j.
  - destruct i;cbn [distance];intros;try lia;reflexivity.
Qed.
Theorem pairs L k p : length (names L)=8+k ->
  exists f g h,layout (house k) L (net k p false) g f /\
    layout (house k) L (net k p true) h f /\ clash L g h.
Proof.
  intro E. assert (N:length (names (house k))=length (names L)) by now rewrite size,E.
  assert (R:test (house k) (neighbours (house k) (net k p false)) (room k (pivot p)) (minimum false)<>
          test (house k) (neighbours (house k) (net k p true)) (room k (pivot p)) (minimum true))
    by (rewrite !correct;discriminate).
  destruct p.
  - eapply (pair (house k) L (net k A false) (net k A true) (room k Eye) (level k Eye) (minimum false) (minimum true) N ltac:(lia) (good _ _ _) (good _ _ _));
      [apply from_core;easy|apply from_core;easy|apply tip_switch|exact R].
  - exact (pair _ _ _ _ _ _ _ _ N ltac:(lia) (good _ _ _) (good _ _ _) (view_B _ _) (view_B _ _) (same_B _) R).
Qed.
