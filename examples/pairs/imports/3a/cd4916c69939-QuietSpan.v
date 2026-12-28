From Stdlib Require Import Arith PeanoNat ZArith Lia Bool Ring List.
Require Import PolynomialRows SplitRows ThreeCorners Segment ScaledRows WordScale
               MixedTail SmallWeights RawPrefix ReadingLayer.
Require WordLifts FlatRoster.
Import ListNotations.
Open Scope Z_scope.
Require Import HeadDegree DiskBudget MoveDisk SplitBudget Selected TwoChildren.
Local Opaque headrow.

Definition small k d := exists i,(i<=1)%nat /\ priced k d 138 d i.
Definition middle k d := exists i,(1<=i<=2)%nat /\ priced k d 138 d i.
Lemma advance_free k d (h:(8<=d)%nat) (start:small k d) : drops k 138 d 0 /\ small k (S d).
Proof.
  destruct start as [i [low [v [u cost]]]].
  destruct (down01 _ _ _ _ _ cost low (MoveDisk.left k 138 d 145)
    (MoveDisk.right k 138 d 145)) as [j [l [p [r [x [y eq]]]]]].
  split.
  - refine (full k d O h i j l _ _ _ _).
    + exists v;split;[lia|exact cost].
    + exists p;split;[lia|exact x].
    + exists r;split;[lia|exact y].
    + lia.
  - exists j. split;[lia|exists p;split;[lia|exact x]].
Qed.

Lemma beyond k d e (h:(8<=d)%nat) (start:small k d) (past:(d<=e)%nat) : drops k 138 e 0.
Proof.
  assert (p:small k e).
  { induction past as [|i lo ih];[assumption|].
    exact (proj2 (advance_free k i ltac:(lia) ih)). }
  exact (proj1 (advance_free k e ltac:(lia) p)).
Qed.

Lemma between k d (h:(8<=d)%nat) (p:middle k d) (l:middle k (S d)) :
     drops k 138 d 0.
Proof.
  destruct p as [i [bound top]].
  destruct (Nat.eq_dec i 2) as [->|no].
  - destruct l as [j [live [w [e a]]]],top as [v [u cost]].
    assert (r:rank j (headrow k 138 (S d) 145)) by (exists w;assumption).
    destruct (down2 _ _ _ _ _ cost r live (MoveDisk.left k 138 d 145)
      (MoveDisk.right k 138 d 145)) as [m [f [ready eq]]].
    refine (full k d O h 2 j m _ _ _ _).
    + exists v;split;[lia|exact cost].
    + exists w;split;[lia|exact a].
    + exists f;split;[lia|exact ready].
    + lia.
  - assert (prior:small k d) by (exists i;split;[lia|exact top]).
    exact (proj1 (advance_free k d h prior)).
Qed.
