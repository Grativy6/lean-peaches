(* A finite way to decide if a graph is in a renamed family. Both
   the decoder and the role assignments can be arbitrary functions. *)
From Stdlib Require Import List ListDec Arith Lia Bool.
Require Import Readers Neighbour Names VisibleRows SevenRoles Places TwoPatterns ClosedPair.
Import ListNotations.
Section Class.
Variables D L:Labels.
Variable start:V L.
Definition paint x y (f:V D->V L) (i:V D) := if eqV D i x then y else f i.
Fixpoint maps (xs:list (V D)) : list (V D->V L) :=
 match xs with
 | []=>[fun _=>start]
 | x::rest=>flat_map (fun y=>map (paint x y) (maps rest)) (names L)
 end.
Lemma appears xs (f:V D->V L) :
   exists g,In g (maps xs) /\ forall i,In i xs -> g i=f i.
Proof.
  induction xs as [|x xs [g [V0 T]]].
  - exists (fun _=>start);split;[now left|intros;contradiction].
  - exists (paint x (f x) g);split.
    + cbn [maps];rewrite in_flat_map. exists (f x). split;[apply every|now apply in_map].
    + intros i H;unfold paint. destruct (eqV D i x) as [->|N];[easy|].
      destruct H as [U|J];[congruence|now apply T].
Qed.

Definition one_layout (E:V D->V D->bool) (g:Graph L) (f:V D->V L) :=
 (if NoDup_dec (eqV L) (map f (names D)) then true else false) &&
 forallb (fun i=>forallb (fun j=>Bool.eqb (adj L g (f i) (f j)) (E i j)) (names D)) (names D).
Definition shape E g := existsb (one_layout E g) (maps (names D)).
Lemma detected E g : length (names L)<=length (names D) ->
    (shape E g=true <-> exists f,layout D L E g f).
Proof.
  intro N;unfold shape;rewrite existsb_exists.
  split.
  - intros [f [_ T]];exists f;unfold one_layout in T.
    apply andb_true_iff in T as [A B0]. split.
    + destruct (NoDup_dec _ _) as [Q|Q];[apply match_order;assumption|discriminate].
    + intros i j;rewrite forallb_forall in B0;specialize (B0 i (every _ i)).
      rewrite forallb_forall in B0;specialize (B0 j (every _ j)). now apply Bool.eqb_true_iff.
  - intros [f [[I V0] T]]. destruct (appears (names D) f) as [r [R F]].
    assert (Y:forall i,r i=f i) by (intro;apply F,every).
    exists r;split;[exact R|]. unfold one_layout;rewrite andb_true_iff,forallb_forall.
    split.
    + destruct (NoDup_dec _ _) as [G|G];[easy|].
      exfalso;apply G. apply nodup_image;[|apply once]. intros i j;rewrite !Y;apply I.
    + intros i _;rewrite forallb_forall;intros j _;rewrite Bool.eqb_true_iff,!Y;apply T.
Qed.
End Class.
Definition inFamily k L (v:V L) g :=
  shape (house k) L v (net k A false) g || shape (house k) L v (net k A true) g.
Lemma inFamily_ok k L (v:V L) g : length (names L)=8+k ->
    (inFamily k L v g=true <-> member k L g).
Proof.
  intro H;assert (N:length (names L)<=length (names (house k))) by (rewrite size,H;lia).
  unfold inFamily,member;rewrite orb_true_iff,!detected by exact N.
  split;[intros [Y|Y];[now exists false|now exists true]|].
  intros [[] F];[now right|now left].
Qed.
