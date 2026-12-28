From Stdlib Require Import Arith List ZArith Bool PeanoNat Lia.
Require Import PolynomialRows SplitRows AffineRows OddSteps OrbitCounts FitWord Cells20.
Import ListNotations.
Open Scope Z_scope.
Local Opaque cell P.

Lemma cover r : 0<=r<256 ->
  (exists h,(h<27)%nat /\ flat_at h (value (cell r))) \/
  (exists h,(h<=27)%nat /\ live_at h (value (cell r))).
Proof.
  intro R. pose proof (every _ R) as H. unfold law in H.
  apply Bool.andb_true_iff in H as [_ H]. apply Bool.orb_true_iff in H as [H|H].
  - left. destruct (cell r) as [|a p];[easy|]. cbn [calm] in H.
    rewrite !Bool.andb_true_iff,Nat.ltb_lt in H. exists (depth a).
    split;[easy|]. apply flat_value;easy.
  - right. destruct (cell r) as [|a [|b t]];try discriminate.
    cbn [rising] in H. rewrite Bool.andb_true_iff,Nat.leb_le in H.
    exists (depth b). split;[easy|]. apply proof;easy.
Qed.
Lemma continuity r u v : 0<=r<256 ->
    ((u-v)*bits 22 | P (place r u)-P (place r v)).
Proof.
  intro R. pose proof (every _ R) as E. unfold law in E. apply Bool.andb_true_iff in E as [E _].
  rewrite !at_cell. destruct (cell r) as [|a p];[apply Z.divide_0_r|].
  assert (F:forallb (high 22) (0::p)=true) by exact E.
  destruct (proj2 (high_value _ _ F) u v) as [z Z]. exists z. cbn [value] in *.
  rewrite <-Z;ring.
Qed.
Lemma seats x : x=place (x mod bits 8) (x/bits 8).
Proof. unfold place. pose proof (Z.div_mod x (bits 8) (nonzero _));lia. Qed.
Lemma align x y : close 8 x y ->
   exists r u v, 0<=r<256 /\ x=place r u /\ y=place r v.
Proof.
  intro H. apply mod_eq in H. exists (x mod bits 8),(x/bits 8),(y/bits 8).
  split;[apply (Z.mod_pos_bound x _ (positive 8))|]. split;[apply seats|rewrite H;apply seats].
Qed.
Lemma paid d x y :
  (4<=d)%nat -> close (4+d) x y -> close (bill d) (P x) (P y).
Proof.
  intros D H. destruct (align x y (reduce 8 (4+d) x y ltac:(lia) H)) as [r [u [v [R [-> ->]]]]].
  replace (4+d)%nat with (8+(d-4))%nat in H by lia.
  apply (shift (d-4) 8 u v r) in H.
  destruct (continuity r u v R) as [a A],H as [b B].
  exists (a*b). unfold bill. replace (18+d)%nat with (22+(d-4))%nat by lia.
  rewrite A,B,concat;ring.
Qed.
Lemma clock d x y :
  (4<=d)%nat -> close (4+d) x y -> (pass d x <-> pass d y).
Proof.
  intros D H. pose proof (paid d x y D H) as P.
  unfold pass. split;intro T.
  - replace (Cells20.P y) with (Cells20.P x-(Cells20.P x-Cells20.P y)) by ring;apply Z.divide_sub_r;easy.
  - replace (Cells20.P x) with (Cells20.P x-Cells20.P y+Cells20.P y) by ring;apply Z.divide_add_r;easy.
Qed.
Lemma locked d x y : pass d x -> pass d y -> close 8 x y -> close (d-1) x y.
Proof.
  intros X Y H. destruct (le_dec d 9) as [K|K];[apply (reduce _ 8);easy || lia|].
  destruct (align _ _ H) as [r [u [v [R [-> ->]]]]].
  unfold pass in X,Y. rewrite at_cell in X,Y.
  destruct (cover r R) as [[h [M T]]|[h [M T]]].
  - pose proof (flat_drop h (bill d) _ T ltac:(unfold bill;lia) u) as A.
    rewrite (lit _ _ X) in A;easy.
  - replace (d-1)%nat with (8+(d-9))%nat by lia. apply shift.
    apply (proj1 (carry h _ (d-9)%nat T u v)). apply (reduce _ (bill d));[unfold bill;lia|].
    unfold close. apply Z.divide_sub_r;easy.
Qed.
