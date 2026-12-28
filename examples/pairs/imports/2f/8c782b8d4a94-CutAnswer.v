(* All sizes, with no assumption that a graph game comes supplied
   with a sufficient encoder or with a particular list of conflicts. *)
From Stdlib Require Import List Arith Lia Bool.
Require Import Readers Neighbour Names FixedObserver VisibleRows Orientation
               BothShapes SevenRoles FirstConflict Places ClosedPair HeavyCount LookupRole.
Section Answers.
Variable L:Labels.
Variable k:nat.
Variable v:V L.
Hypothesis amount : length (names L)=8+k.

Lemma constant_edge g h : clash L g h ->
    inFamily k L v g=inFamily k L v h.
Proof.
  intro R;apply eq_true_iff_eq;rewrite !inFamily_ok by assumption.
  split;intro F;[exact (closed_family _ _ _ _ F R)|exact (closed_family _ _ _ _ F (Orientation.back _ _ _ R))].
Qed.
Lemma constant_shape g h : same_shape L g h ->
    inFamily k L v g=inFamily k L v h.
Proof.
  intro R;apply eq_true_iff_eq;rewrite !inFamily_ok by assumption.
  split;intro F;[exact (unchanged _ _ _ _ F R)|exact (unchanged _ _ _ _ F (invert _ _ _ R))].
Qed.
Definition bit a b (g:Graph L) := xorb (leaf L g) (if inFamily k L v g then a else b).
Lemma works a b : valid L (bit a b).
Proof.
  split.
  - apply proper_iff. intros g h R.
    unfold bit. rewrite (constant_edge _ _ R).
    pose proof (opposite L _ _ R).
    destruct (leaf L g),(leaf L h),(if inFamily k L v h then a else b);cbn;congruence.
  - intros g h R. unfold bit;now rewrite (constant_shape _ _ R),(same_leaf _ _ _ R).
Qed.
Lemma choose g h : member k L g -> ~member k L h ->
   forall x y,exists b,valid L b /\ b g=x /\ b h=y.
Proof.
  intros G H x y.
  assert (I:inFamily k L v g=true) by (apply inFamily_ok;assumption).
  assert (O:inFamily k L v h=false) by
    (apply not_true_is_false;rewrite inFamily_ok by exact amount;assumption).
  exists (bit (xorb (leaf L g) x) (xorb (leaf L h) y)).
  split;[apply works|].
  unfold bit;rewrite I,O. destruct (leaf L g),(leaf L h),x,y;easy.
Qed.
End Answers.

Lemma eight L : 8<=length (names L) -> free L.
Proof.
  intro N;set (k:=length (names L)-8). assert (T:length (names L)=8+k) by (unfold k;lia).
  destruct (pairs L k TwoPatterns.A T) as [f [x [g [U [G E]]]]].
  destruct (pairs L k TwoPatterns.B T) as [u [y [h [V0 [H R]]]]].
  exists g,h. split;[exists x;exact (Orientation.back _ _ _ E)|]. split;[exists y;exact (Orientation.back _ _ _ R)|].
  apply (choose _ k (f (room k Eye)) T).
  - now exists true,f.
  - exact (separate _ _ _ _ H).
Qed.
Theorem activity L : active_pair L <-> 7<=length (names L).
Proof.
  split;[apply no_edge|].
  intro H;destruct (Nat.eq_dec (length (names L)) 7) as [N|N].
  - now apply at_seven.
  - destruct (eight L ltac:(lia)) as [g [h [G _]]];now exists g.
Qed.
Theorem freedom L : free L <-> 8<=length (names L).
Proof. split;[apply no_two|apply eight]. Qed.
Theorem all_answers L : all_four L <-> 8<=length (names L).
Proof. split;[apply no_four|intro H;now apply freedom_gives_all,eight]. Qed.
