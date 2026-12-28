From Stdlib Require Import Arith Bool List Lia.
Require Import CutMenus Score10 Twenty10 Prune10 Scale10 Couple10 Limits10
   Prize10 Advice10 Fees10 Rotate10.

Definition nearPair x :=
  match x with 2|3|7=>1 |4|5=>3 |8|9=>10|_=>0 end.
Definition three x :=
  match x with 2=>1 |3|4|5=>15 |6|7=>4 |8|9=>18 |_=>0 end.

Theorem shared_rate x : sharp x x x x 20.
Proof.
  split.
  - exists fixed. split;[reflexivity|].
    exact (conj (needed_phase _ _ _ no_hint 2 ltac:(unfold phase;lia))
      (conj (needed_phase _ _ _ no_hint 4 ltac:(unfold phase;lia))
        (conj (needed_phase _ _ _ no_hint 8 ltac:(unfold phase;lia))
          (needed_phase _ _ _ no_hint 6 ltac:(unfold phase;lia))))).
  - intros q p [g [_ [a [b [c d]]]]]. apply (minimal q p (g x)).
    apply reduction. intros h t. destruct t as [-> | [-> | [-> | ->]]];assumption.
Qed.

Definition except h := if h=?6 then 1 else 0.
Definition isolated (i:nat) := if i=?0 then three else permute three.
Lemma one : plan 19 except isolated.
Proof. apply correct;vm_compute;reflexivity. Qed.

Theorem isolated_rate x y : x<>y -> sharp x x x y 19.
Proof.
  intro ne. split.
  - exists (fun i=>if Nat.eq_dec i x then three else permute three).
    split;[intros _ i;destruct (Nat.eq_dec i x);reflexivity|].
    destruct (Nat.eq_dec x x),(Nat.eq_dec y x);try congruence.
    exact (conj (needed_phase _ _ _ one 2 ltac:(unfold phase;lia))
      (conj (needed_phase _ _ _ one 4 ltac:(unfold phase;lia))
        (conj (needed_phase _ _ _ one 8 ltac:(unfold phase;lia))
          (needed_phase _ _ _ one 6 ltac:(unfold phase;lia))))).
  - intros q p [g [_ [a [b [c _]]]]]. destruct (le_dec 19 q) as [l|l];[exact l|].
    destruct (normalize _ _ p ltac:(lia) a) as [f [m [e [u v]]]].
    pose proof (detected_on q f (m 2 a) (m 4 b) (m 8 c) ltac:(contradiction) e v) as k.
    assert (E:passed q=true) by (apply existsb_exists;exists (f 2);now split).
    rewrite (none_small q ltac:(lia)) in E. discriminate.
Qed.

Theorem opposite_rate x y : x<>y -> sharp x y x y 15.
Proof.
  intro ne. split.
  - exists (fun i=>if Nat.eq_dec i x then informed 1 else informed 0).
    split;[intros _ i;destruct (Nat.eq_dec i x);reflexivity|].
    destruct (Nat.eq_dec x x),(Nat.eq_dec y x);try congruence.
    exact (conj (needed_phase _ _ _ one_hint 2 ltac:(unfold phase;lia))
      (conj (needed_phase _ _ _ one_hint 4 ltac:(unfold phase;lia))
        (conj (needed_phase _ _ _ one_hint 8 ltac:(unfold phase;lia))
          (needed_phase _ _ _ one_hint 6 ltac:(unfold phase;lia))))).
  - intros q p [g [_ [a [_ [b _]]]]]. destruct (le_dec 15 q) as [l|l];[exact l|].
    destruct (normalize _ _ p ltac:(lia) a) as [f [m [e [v bound]]]].
    exact (excludes _ _ _ _ no_pair v (double_visible q f (m _ a) (m _ b) e bound)).
Qed.

Definition bestBit (h:nat) := if h<=?4 then 1 else 0.
Definition adjacentMaker (i:nat) :=
  if i=?1 then nearPair else permute (permute nearPair).
Lemma two : plan 12 bestBit adjacentMaker.
Proof. apply correct;vm_compute;reflexivity. Qed.

Theorem adjacent_rate x y : x<>y -> sharp x x y y 12.
Proof.
  intro ne. split.
  - exists (fun i=>if Nat.eq_dec i x then nearPair else permute (permute nearPair)).
    split;[intros _ i;destruct (Nat.eq_dec i x);reflexivity|].
    destruct (Nat.eq_dec x x),(Nat.eq_dec y x);try congruence.
    exact (conj (needed_phase _ _ _ two 2 ltac:(unfold phase;lia))
      (conj (needed_phase _ _ _ two 4 ltac:(unfold phase;lia))
        (conj (needed_phase _ _ _ two 8 ltac:(unfold phase;lia))
          (needed_phase _ _ _ two 6 ltac:(unfold phase;lia))))).
  - intros q p [g [_ [a _]]]. destruct (le_dec 12 q) as [l|l];[exact l|].
    destruct (normalize _ _ p ltac:(lia) a) as [f [m [e [v bound]]]].
    exact (excludes _ _ _ _ no_one v (first_visible q f (m _ a) e bound)).
Qed.
