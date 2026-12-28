From Stdlib Require Import ZArith Lia.
Require Import SevenDesk CutPairs.
Open Scope Z_scope.

Definition porch := shape (mk 17 7 47 0 0 0 0).
Definition dust := shape (mk 16 6 47 0 1 0 0).
Definition equalQ := shape (mk 17 7 45 0 0 0 0).
Definition received := packet 22 64 17 54 7 47 71.
Definition rival (f:bool) := if f then dust else porch.
Definition answer f y := read (protocol f) y.
Definition displayed x q f y := same x y /\ q=answer f y.

Theorem vectors : realized porch /\ realized dust /\ realized equalQ.
Proof.
  split;[exists (mk 17 7 47 0 0 0 0)|split;[exists (mk 16 6 47 0 1 0 0)|exists (mk 17 7 45 0 0 0 0)]].
  all:
    split;[unfold sound;cbn [a b c d u v w];lia|intro;reflexivity].
Qed.

Theorem figures :
    same porch (packet 24 64 17 54 7 47 71) /\ same dust (packet 22 64 17 54 7 47 73) /\
    same equalQ (packet 24 62 17 52 7 45 69) /\
    answer false porch=797 /\ answer true dust=797 /\ answer true porch=783 /\
    answer false equalQ=765 /\ answer true equalQ=765.
Proof. repeat split;try (intro;reflexivity). Qed.

Theorem allowed f : possible received 797 f (rival f).
Proof.
  destruct f.
  - split;[apply balanced|]. right. split;[reflexivity|]. exists p;intros i ne;destruct i;congruence || reflexivity.
  - split;[apply balanced|]. right. split;[reflexivity|]. exists ab;intros i ne;destruct i;congruence || reflexivity.
Qed.

Theorem exactly f y : possible received 797 f y <-> same y (rival f).
Proof.
  split;[intro h;exact (unique _ _ _ _ _ h (allowed f))|intro h].
  destruct (allowed f) as [t [x|[q [i u]]]].
  - split;[rewrite (same_total _ _ h);assumption|]. left. intro j. rewrite h. exact (x j).
  - split;[rewrite (same_total _ _ h);assumption|]. right. split.
    + rewrite (same_read _ _ _ h). exact q.
    + exists i. intros j e. rewrite h. exact (u j e).
Qed.

Definition agreementAt k := forall f l y z,
  possible received 797 f y -> possible received 797 l z -> (y ab<=k <-> z ab<=k).

Theorem cutoff k : agreementAt k <-> k<22 \/ 24<=k.
Proof.
  split.
  - intro h. specialize (h _ _ _ _ (allowed false) (allowed true)).
    change (24<=k <-> 22<=k) in h;lia.
  - intros h f l y z left right.
    apply exactly in left,right. rewrite left,right.
    assert (amount:forall u,rival u ab=if u then 22 else 24) by (intros [];reflexivity).
    rewrite !amount. destruct f,l;lia.
Qed.
