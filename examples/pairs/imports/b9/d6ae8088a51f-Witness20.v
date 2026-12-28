From Stdlib Require Import Arith List Bool ZArith Lia PeanoNat.
Require Import PolynomialRows SplitRows AffineRows OddSteps FitWord Cells20 RowCharge.
Import ListNotations.
Open Scope Z_scope.

Definition addresses := [5;6;7;8;9;10;11;12;13;14;15;16;17;18;19;20;41;99;146;196].
Lemma fixed : forallb (fun r=>rising (cell r)) addresses=true.
Proof. vm_compute;reflexivity. Qed.
Lemma slow : live_at 27 (value (cell 18)).
Proof. apply proof;vm_compute;reflexivity. Qed.
Lemma close_pair : obs 6 13=obs 6 20 /\ ~close 1 13 20.
Proof.
  split;[vm_compute;reflexivity|rewrite mod_eq;vm_compute;discriminate].
Qed.

Local Opaque cell P word.
Lemma move r i : close 8 (place r i) r.
Proof. exists i. unfold place;ring. Qed.
Lemma future r h : live_at h (value (cell r)) ->
  forall (d:nat) N,exists x,N<=x /\ pass d x /\ close 8 x r.
Proof.
  intros A d N.
  destruct (lift _ _ A (bill d) 0 (Z.max 0 (N-r)) (Z.divide_0_r _)) as [u [U H]].
  exists (place r u). split.
  - change (N<=r+256*u);lia.
  - split;[|apply move]. unfold pass. rewrite at_cell.
    unfold close in H. rewrite Z.sub_0_r in H. apply (lower _ (h+bill d));easy || lia.
Qed.
Theorem recurring r : In r addresses ->
  forall (d:nat) N,exists x,N<=x /\ pass d x /\ close 8 x r.
Proof.
  intro H. pose proof fixed as T. rewrite forallb_forall in T. specialize (T _ H).
  assert (V:forall l,rising l=true -> exists h, live_at h (value l)).
  { intros [|a [|b t]] E;[discriminate E|discriminate E|]. cbn [rising] in E.
    apply Bool.andb_true_iff in E as [_ U]. exists (depth b). now apply proof. }
  destruct (V _ T) as [h U]. apply (future _ h U).
Qed.

Definition cap d L := if Nat.ltb L 7 then O else Nat.max (S L) (d-1).
Definition decideZ d L B N :=
  forall x y,N<=x -> N<=y -> pass d x -> pass d y -> obs L x=obs L y -> close B x y.
Lemma at_six d L B N : (L<=6)%nat -> decideZ d L B N -> (B=0)%nat.
Proof.
  intros L6 G.
  destruct (recurring 13 ltac:(do 8 right;left;easy) d N) as [x [X [A U]]].
  destruct (recurring 20 ltac:(do 15 right;left;easy) d N) as [y [Y [C V]]].
  destruct close_pair as [E H].
  assert (T:obs L x=obs L y).
  { apply (shorter _ _ _ _ L6).
    rewrite (congruent 6 x 13 (reduce 7 8 _ _ ltac:(lia) U)),
            (congruent 6 y 20 (reduce 7 8 _ _ ltac:(lia) V));easy. }
  specialize (G _ _ X Y A C T). destruct B;[easy|].
  exfalso. apply H. apply (chain _ _ x);[apply turn;exact (reduce 1 8 _ _ ltac:(lia) U)|].
  exact (chain _ _ _ _ (reduce 1 (S B) _ _ ltac:(lia) G) (reduce 1 8 _ _ ltac:(lia) V)).
Qed.

Lemma at_seven d L B N : (7<=L)%nat -> decideZ d L B N -> (B<=Nat.max (S L) (d-1))%nat.
Proof.
  intros J G. set (k:=Nat.max (S L) (d-1)). set (u:=(k-8)%nat).
  assert (K:k=(8+u)%nat) by (unfold u,k;lia).
  destruct (lift _ _ slow u 0 (Z.max N 0) (Z.divide_0_r _)) as [i [I H]].
  set (j:=i+bits u).
  assert (A:pass d (place 18 i)).
  { unfold pass. rewrite at_cell. unfold close in H. rewrite Z.sub_0_r in H.
    apply (lower _ (27+u));[unfold bill,k in *;lia|easy]. }
  assert (C:pass d (place 18 j)).
  { unfold pass. rewrite at_cell.
    pose proof (proj1 slow) as W. unfold close in H. rewrite Z.sub_0_r in H.
    assert (T:close u j i) by (exists 1;unfold j;ring).
    pose proof (proj2 (carry 27 _ u slow j i) T) as V.
    apply (lower _ (27+u));[unfold bill,k in *;lia|].
    replace (value (cell 18) j) with
       ((value (cell 18) j-value (cell 18) i)+value (cell 18) i) by ring.
    apply Z.divide_add_r;easy. }
  assert (F:place 18 j-place 18 i=bits k).
  { rewrite K,concat. unfold place,j;ring. }
  assert (T : close k (place 18 j) (place 18 i)) by (exists 1;lia).
  assert (U : N<=place 18 i) by (change (N<=18+256*i);lia).
  pose proof (positive k).
  pose proof (G (place 18 j) _ ltac:(lia) U C A
    (congruent L _ _ (reduce (S L) k _ _ ltac:(unfold k;lia) T))) as V.
  destruct (le_dec B k);[easy|].
  apply (reduce (S k) B _ _ ltac:(lia)) in V.
  destruct V as [z Z]. rewrite twice in Z.
  destruct (Z_le_dec z 0);nia.
Qed.
