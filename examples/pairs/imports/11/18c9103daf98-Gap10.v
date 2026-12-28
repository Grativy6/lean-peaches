From Stdlib Require Import Arith List Bool Lia.
Require Import CutMenus Score10 Cuts10.
Import ListNotations.

Lemma phase_two m n : 2<=m -> m mod 10=2 -> 4<=n -> collisionAt m n.
Proof.
  intros l h b.
  assert (x:cut m B [2*m-1;2*m;2*m+1;2*m+2]).
  { split;[repeat constructor;cbn [In];lia|].
    exists (2*m-1),(2*m+2). intro x. rewrite member. cbn [In lo hi]. lia. }
  assert (y:cut m C [2*m-2;2*m-1;2*m+2;2*m+3]).
  { split;[repeat constructor;cbn [In];lia|].
    exists (2*m-2),(2*m+3). intro y. rewrite member. cbn [In lo hi]. lia. }
  exists B,C,[2*m-1;2*m;2*m+1;2*m+2],[2*m-2;2*m-1;2*m+2;2*m+3]. split;[discriminate|].
  refine (conj x (conj y (conj b (conj b _)))).
  apply (proj2 (same_iff _ _ _ _ _ l x y)). intro z. rewrite h.
  change (score (mark z) [2*m-1;2*m;2*m+1;2*m+2] + (mark z 2+mark z 7) =
          score (mark z) [2*m-2;2*m-1;2*m+2;2*m+3] + (mark z 4+mark z 5)).
  cbn [score].
  pose proof (Nat.div_mod m 10 ltac:(lia)).
  replace ((2*m-2) mod 10) with 2 by (apply (Nat.mod_unique _ _ (2*(m/10)));lia).
  replace ((2*m-1) mod 10) with 3 by (apply (Nat.mod_unique _ _ (2*(m/10)));lia).
  replace ((2*m) mod 10) with 4 by (apply (Nat.mod_unique _ _ (2*(m/10)));lia).
  replace ((2*m+1) mod 10) with 5 by (apply (Nat.mod_unique _ _ (2*(m/10)));lia).
  replace ((2*m+2) mod 10) with 6 by (apply (Nat.mod_unique _ _ (2*(m/10)));lia).
  replace ((2*m+3) mod 10) with 7 by (apply (Nat.mod_unique _ _ (2*(m/10)));lia).
  lia.
Qed.

Lemma other4 m n : 2<=m -> m mod 10=4 -> 2<=n -> collisionAt m n.
Proof.
  intros l h b. pose proof (Nat.div_mod m 10 ltac:(lia)).
  assert (x:cut m B [8;9]).
  { split;[repeat constructor;cbn [In];lia|].
    exists (8),(9). intro x. rewrite member. cbn [In lo hi]. lia. }
  assert (y:cut m C [3;4]).
  { split;[repeat constructor;cbn [In];lia|].
    exists (3),(4). intro y. rewrite member. cbn [In lo hi]. lia. }
  exists B,C,[8;9],[3;4]. split;[discriminate|].
  refine (conj x (conj y (conj b (conj b _)))).
  apply (proj2 (same_iff _ _ _ _ _ l x y)). intro z. rewrite h.
  change (mark z 8+(mark z 9+0)+(mark z 4+mark z 3) =
      mark z ((3) mod 10)+(mark z ((4) mod 10)+0)+(mark z 8+mark z 9)).
  change ((3) mod 10) with 3. change ((4) mod 10) with 4.
  lia.
Qed.

Lemma other8 m n : 2<=m -> m mod 10=8 -> 2<=n -> collisionAt m n.
Proof.
  intros l h b. pose proof (Nat.div_mod m 10 ltac:(lia)).
  assert (x:cut m A [6;7]).
  { split;[repeat constructor;cbn [In];lia|].
    exists (6),(7). intro x. rewrite member. cbn [In lo hi]. lia. }
  assert (y:cut m C [1;2]).
  { split;[repeat constructor;cbn [In];lia|].
    exists (1),(2). intro y. rewrite member. cbn [In lo hi]. lia. }
  exists A,C,[6;7],[1;2]. split;[discriminate|].
  refine (conj x (conj y (conj b (conj b _)))).
  apply (proj2 (same_iff _ _ _ _ _ l x y)). intro z. rewrite h.
  change (mark z 6+(mark z 7+0)+(mark z 1+mark z 2) =
      mark z ((1) mod 10)+(mark z ((2) mod 10)+0)+(mark z 6+mark z 7)).
  change ((1) mod 10) with 1. change ((2) mod 10) with 2.
  lia.
Qed.

Lemma other6 m n : 2<=m -> m mod 10=6 -> 2<=n -> collisionAt m n.
Proof.
  intros l h b. pose proof (Nat.div_mod m 10 ltac:(lia)).
  assert (x:cut m A [2;3]).
  { split;[repeat constructor;cbn [In];lia|].
    exists (2),(3). intro x. rewrite member. cbn [In lo hi]. lia. }
  assert (y:cut m C [2*m-1;2*m+2]).
  { split;[repeat constructor;cbn [In];lia|].
    exists (2*m-1),(2*m+2). intro y. rewrite member. cbn [In lo hi]. lia. }
  exists A,C,[2;3],[2*m-1;2*m+2]. split;[discriminate|].
  refine (conj x (conj y (conj b (conj b _)))).
  apply (proj2 (same_iff _ _ _ _ _ l x y)). intro z. rewrite h.
  change (mark z 2+(mark z 3+0)+(mark z 1+mark z 4) =
      mark z ((2*m-1) mod 10)+(mark z ((2*m+2) mod 10)+0)+(mark z 2+mark z 3)).
  replace ((2*m-1) mod 10) with 1 by (apply (Nat.mod_unique _ _ (2*(m/10)+1));lia).
  replace ((2*m+2) mod 10) with 4 by (apply (Nat.mod_unique _ _ (2*(m/10)+1));lia).
  lia.
Qed.

Theorem cuts m : 2<=m -> phase (m mod 10) -> forall n,collisionAt m n <-> limit m<=n.
Proof.
  intros l h n. split;[exact (lower_bound _ _ l h)|].
  unfold limit. intro u. destruct h as [p|[p|[p|p]]];rewrite p in u.
  - exact (phase_two m n l p u).
  - exact (other4 m n l p u).
  - exact (other8 m n l p u).
  - exact (other6 m n l p u).
Qed.
