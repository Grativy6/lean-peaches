From Stdlib Require Import Arith List Lia.
Require Import CutMenus Score10 Scale10 Advice10.
Import ListNotations.

Definition possible (z:Prop) q a b c d := exists g:Maker,
   (z->forall i,g i 0=0) /\ passes q (g a) 2 /\ passes q (g b) 4 /\
   passes q (g c) 8 /\ passes q (g d) 6.
Definition sharp a b c d n := possible True n a b c d /\
  forall q,0<q -> possible False q a b c d -> n<=q.

Definition turn x :=
  match x with
  | 2=>4 |4=>8 |8=>6 |6=>2
  | 7=>3 |3=>5 |5=>9 |9=>7
  | _=>x end.
Definition permute (w:nat->nat) x := w (turn x).
Lemma rotate_amount w h i : phase h -> amount (permute w) h i = amount w (turn h) i.
Proof. intros [-> | [-> | [-> | ->]]];destruct i;reflexivity. Qed.
Lemma turn_small x : x<10 -> turn x<10.
Proof. intro h. destruct x as [|[|[|[|[|[|[|[|[|[|x]]]]]]]]]];cbn;lia. Qed.
Lemma rotate_one q h w : phase h -> passes q w (turn h) -> passes q (permute w) h.
Proof.
  intros p e i j x y l r s. rewrite !rotate_amount in s by assumption.
  exact (e i j _ _ (turn_small _ l) (turn_small _ r) s).
Qed.
Lemma rotate z q a b c d : possible z q a b c d -> possible z q b c d a.
Proof.
  intros [g [h [u [v [w t]]]]]. exists (fun i=>permute (g i)).
  split;[exact (fun f i=>h f i)|].
  split;[exact (rotate_one q 2 (g b) ltac:(unfold phase;lia) v)|].
  split;[exact (rotate_one q 4 (g c) ltac:(unfold phase;lia) w)|].
  split;[exact (rotate_one q 8 (g d) ltac:(unfold phase;lia) t)|].
  exact (rotate_one q 6 (g a) ltac:(unfold phase;lia) u).
Qed.

Theorem spin a b c d n : sharp a b c d n -> sharp b c d a n.
Proof.
  intros [h u]. split;[exact (rotate _ _ _ _ _ _ h)|].
  intros q p g. apply (u q p).
  exact (rotate _ _ _ _ _ _ (rotate _ _ _ _ _ _ (rotate _ _ _ _ _ _ g))).
Qed.

Theorem enough_for (t:Hint) n : 0<n -> sharp (t 2) (t 4) (t 8) (t 6) n ->
    forall l,budget t l <-> n<=l.
Proof.
  intros pos [a b] l. split.
  - intros [q [p [m [g h]]]]. apply (Nat.le_trans _ q _);[|exact m]. apply (b q p).
    exists g. split;[contradiction|]. repeat split;apply (needed_phase _ _ _ h);unfold phase;lia.
  - intro k. destruct a as [g [z [s [u [v w]]]]]. exists n.
    split;[assumption|]. split;[assumption|]. exists g. apply enough.
    intros i e. split;[exact (z I _)|]. destruct e as [-> | [-> | [-> | ->]]];assumption.
Qed.
