From Stdlib Require Import ZArith Lia Reals Lra.
Require Import Guard Reports Sweep BandCases DialSets.
Local Abbreviation K := R.
Local Abbreviation Inside := (inside R Rle IZR).
Local Abbreviation Full := (Certified R 0%R Rplus Rmult Rminus Rlt).
Local Abbreviation Scaled := (InsideScaled R Rmult Rle IZR).
Open Scope Z_scope.

Definition cell (n u d a b : Zed) :=
  bothI (strictRound (n*u) d (nearest (n*u) d))
   (bothI (strictRound (n*a) trillion (nearest (n*u) d))
          (strictRound (n*b) trillion (nearest (n*u) d))).

Definition attests (n : Zed) (s : Stamp) (k : Zed) :=
  bothI (cell n (arcRawX (moment s)) (arcDen (moment s)) (zx (center s)) (zx (offsetBy s k)))
        (cell n (arcRawY (moment s)) (arcDen (moment s)) (zy (center s)) (zy (offsetBy s k))).

Definition sameCells (n : Zed) (p q r s t : Stamp) :=
  bothI (attests n p 3) (bothI (attests n q (-3)) (bothI (attests n r 3)
    (bothI (attests n s (-3)) (attests n t 3)))).

Theorem cells_law (n:Zed) (p q r s t:Stamp) (h:coexist n p q r s t=true) :
    sameCells n p q r s t.
Proof.
  unfold coexist,pairB,shareB,strictB,ltB,andB in h.
  repeat rewrite Bool.andb_true_iff in h.
  repeat rewrite Z.ltb_lt in h. exact h.
Qed.

Definition Plan (d:nat) (p q r s t:Stamp) :=
  (d<12)%nat /\ table (tenPow d) p q r s t /\ covers p q r s t /\ opposing p q r s t /\
  forall n:nat, (n<12)%nat -> n<>d -> coexist (tenPow n) p q r s t = true.

Local Opaque coexist.
Theorem seven_law : Plan 7%nat s70 s71 s72 s73 s74.
Proof.
  split. lia. split. exact seven_table. split. exact seven_corner. split. exact seven_rivals.
  pose proof seven_shared as h. unfold sevenB,andB in h.
  apply (proj1 (Bool.andb_true_iff _ _)) in h. destruct h as [a h].
  apply (proj1 (Bool.andb_true_iff _ _)) in h. destruct h as [b h].
  apply (proj1 (Bool.andb_true_iff _ _)) in h. destruct h as [c h].
  apply (proj1 (Bool.andb_true_iff _ _)) in h. destruct h as [d h].
  apply (proj1 (Bool.andb_true_iff _ _)) in h. destruct h as [e h].
  apply (proj1 (Bool.andb_true_iff _ _)) in h. destruct h as [f h].
  apply (proj1 (Bool.andb_true_iff _ _)) in h. destruct h as [g h].
  apply (proj1 (Bool.andb_true_iff _ _)) in h. destruct h as [l h].
  apply (proj1 (Bool.andb_true_iff _ _)) in h. destruct h as [i h].
  apply (proj1 (Bool.andb_true_iff _ _)) in h. destruct h as [j h].
  rename h into k. rename l into h.
  intros n lo ne. destruct n as [|n]. exact a.
  destruct n as [|n]. exact b.
  destruct n as [|n]. exact c.
  destruct n as [|n]. exact d.
  destruct n as [|n]. exact e.
  destruct n as [|n]. exact f.
  destruct n as [|n]. exact g.
  destruct n as [|n]. contradiction.
  destruct n as [|n]. exact h.
  destruct n as [|n]. exact i.
  destruct n as [|n]. exact j.
  destruct n as [|n]. exact k.
  lia.
Qed.

Theorem eight_law : Plan 8%nat s80 s81 s82 s83 s84.
Proof.
  split. lia. split. exact eight_table. split. exact eight_corner. split. exact eight_rivals.
  pose proof eight_shared as h. unfold eightB,andB in h.
  apply (proj1 (Bool.andb_true_iff _ _)) in h. destruct h as [a h].
  apply (proj1 (Bool.andb_true_iff _ _)) in h. destruct h as [b h].
  apply (proj1 (Bool.andb_true_iff _ _)) in h. destruct h as [c h].
  apply (proj1 (Bool.andb_true_iff _ _)) in h. destruct h as [d h].
  apply (proj1 (Bool.andb_true_iff _ _)) in h. destruct h as [e h].
  apply (proj1 (Bool.andb_true_iff _ _)) in h. destruct h as [f h].
  apply (proj1 (Bool.andb_true_iff _ _)) in h. destruct h as [g h].
  apply (proj1 (Bool.andb_true_iff _ _)) in h. destruct h as [l h].
  apply (proj1 (Bool.andb_true_iff _ _)) in h. destruct h as [i h].
  apply (proj1 (Bool.andb_true_iff _ _)) in h. destruct h as [j h].
  rename h into k. rename l into h.
  intros n lo ne. destruct n as [|n]. exact a.
  destruct n as [|n]. exact b.
  destruct n as [|n]. exact c.
  destruct n as [|n]. exact d.
  destruct n as [|n]. exact e.
  destruct n as [|n]. exact f.
  destruct n as [|n]. exact g.
  destruct n as [|n]. exact h.
  destruct n as [|n]. contradiction.
  destruct n as [|n]. exact i.
  destruct n as [|n]. exact j.
  destruct n as [|n]. exact k.
  lia.
Qed.

Theorem nine_law : Plan 9%nat s90 s91 s92 s93 s94.
Proof.
  split. lia. split. exact nine_table. split. exact nine_corner. split. exact nine_rivals.
  pose proof nine_shared as h. unfold nineB,andB in h.
  apply (proj1 (Bool.andb_true_iff _ _)) in h. destruct h as [a h].
  apply (proj1 (Bool.andb_true_iff _ _)) in h. destruct h as [b h].
  apply (proj1 (Bool.andb_true_iff _ _)) in h. destruct h as [c h].
  apply (proj1 (Bool.andb_true_iff _ _)) in h. destruct h as [d h].
  apply (proj1 (Bool.andb_true_iff _ _)) in h. destruct h as [e h].
  apply (proj1 (Bool.andb_true_iff _ _)) in h. destruct h as [f h].
  apply (proj1 (Bool.andb_true_iff _ _)) in h. destruct h as [g h].
  apply (proj1 (Bool.andb_true_iff _ _)) in h. destruct h as [l h].
  apply (proj1 (Bool.andb_true_iff _ _)) in h. destruct h as [i h].
  apply (proj1 (Bool.andb_true_iff _ _)) in h. destruct h as [j h].
  rename h into k. rename l into h.
  intros n lo ne. destruct n as [|n]. exact a.
  destruct n as [|n]. exact b.
  destruct n as [|n]. exact c.
  destruct n as [|n]. exact d.
  destruct n as [|n]. exact e.
  destruct n as [|n]. exact f.
  destruct n as [|n]. exact g.
  destruct n as [|n]. exact h.
  destruct n as [|n]. exact i.
  destruct n as [|n]. contradiction.
  destruct n as [|n]. exact j.
  destruct n as [|n]. exact k.
  lia.
Qed.

Definition Taken (s:Stamp) (d:Zed) (p:XY K) :=
  exists a b:Zed, reported 1 (d*arcRawX (moment s)) (arcDen (moment s)) a /\
    reported 1 (d*arcRawY (moment s)) (arcDen (moment s)) b /\ Inside (2*a,2*b) p.

Definition Later (s:Stamp) (g:Zed) (p:XY K) :=
  exists a b:Zed, reported g (trillion*arcRawX (moment s)) (arcDen (moment s)) a /\
    reported g (trillion*arcRawY (moment s)) (arcDen (moment s)) b /\
    Scaled g a (Guard.x R p) /\ Scaled g b (Guard.y R p).

Theorem integer_law (n d c a:Z) (h:strictRound n d c) (g:reported 1 n d a) : a=c.
Proof.
  unfold strictRound,strictI,absI in h. unfold reported,weakI,absI in g.
  assert (0<d) by lia.
  assert (-d < 2*(n-c*d) < d) by lia.
  assert (-d <= 2*(n-a*d) <= d) by lia.
  destruct (Z.lt_trichotomy a c) as [less|[eq|gt]];nia.
Qed.

Theorem target_law (s:Stamp) (d:Zed) (p:XY K) (cal:sound d s) :
    Taken s d p <-> Inside (dbl s) p.
Proof.
  destruct (proj1 cal) as [sx sy].
  split.
  - intros [a [b [ha [hb v]]]]. rewrite (integer_law _ _ _ _ sx ha),(integer_law _ _ _ _ sy hb) in v. exact v.
  - intros h. exists (zx (coarse s)),(zy (coarse s)).
    split. unfold reported. rewrite Z.mul_1_l. exact (Z.lt_le_incl _ _ sx).
    split. unfold reported. rewrite Z.mul_1_l. exact (Z.lt_le_incl _ _ sy). exact h.
Qed.

Theorem later_law (s:Stamp) (d g:Zed) (p:XY K)
    (cal:sound d s) (pos:1<=g) (h:Later s g p) : Inside (fine s) p.
Proof.
  destruct h as [a [b [ha [hb [v w]]]]].
  destruct (band_law _ _ _ _ _ (proj1 (proj2 cal)) ha pos) as [v1 v2].
  destruct (band_law _ _ _ _ _ (proj2 (proj2 cal)) hb pos) as [w1 w2].
  pose proof (scale_band R 0%R Rmult Rle Rlt IZR IZR_lt eq_refl mult_IZR
     Rle_trans IZR_le (ltac:(intros;nra))) as step0.
  assert (z:0<g) by lia.
  exact (conj (step0 _ _ _ _ z v1 v2 v) (step0 _ _ _ _ z w1 w2 w)).
Qed.

Theorem at_peak_law {m:nat} {p q r s t:Stamp} (plan:Plan m p q r s t)
    (a b c d e:XY K) (ha:Taken p (tenPow m) a) (hb:Taken q (tenPow m) b)
    (hc:Taken r (tenPow m) c) (hd:Taken s (tenPow m) d) (he:Taken t (tenPow m) e) :
    Full a b c d e.
Proof.
  destruct plan as [_ [[_ [p1 [p2 [p3 [p4 p5]]]]] [[pass _] _]]].
  exact (box_law pass (proj1 (target_law _ _ _ p1) ha) (proj1 (target_law _ _ _ p2) hb)
    (proj1 (target_law _ _ _ p3) hc) (proj1 (target_law _ _ _ p4) hd) (proj1 (target_law _ _ _ p5) he)).
Qed.

Theorem tail_law {m:nat} {p q r s t:Stamp} (plan:Plan m p q r s t) (k:nat)
    (a b c d e:XY K) (ha:Later p (tenPow k) a) (hb:Later q (tenPow k) b)
    (hc:Later r (tenPow k) c) (hd:Later s (tenPow k) d) (he:Later t (tenPow k) e) :
    Full a b c d e.
Proof.
  destruct plan as [_ [[_ [p1 [p2 [p3 [p4 p5]]]]] [[_ pass] _]]].
  pose proof (proj1 (decimal_law k)) as z.
  exact (box_law pass (later_law _ _ _ _ p1 z ha) (later_law _ _ _ _ p2 z hb)
    (later_law _ _ _ _ p3 z hc) (later_law _ _ _ _ p4 z hd) (later_law _ _ _ _ p5 z he)).
Qed.

Definition Result (m:nat) (p q r s t:Stamp) (n:nat) :=
  (n=m /\ forall a b c d e:XY K, Taken p (tenPow n) a -> Taken q (tenPow n) b ->
    Taken r (tenPow n) c -> Taken s (tenPow n) d -> Taken t (tenPow n) e -> Full a b c d e) \/
  ((n<12)%nat /\ n<>m /\ opposing p q r s t /\ sameCells (tenPow n) p q r s t) \/
  ((12<=n)%nat /\ exists k, n=(12+k)%nat /\ tenPow n = trillion*tenPow k /\ forall a b c d e:XY K,
    Later p (tenPow k) a -> Later q (tenPow k) b -> Later r (tenPow k) c ->
    Later s (tenPow k) d -> Later t (tenPow k) e -> Full a b c d e).

Theorem precision_law {m:nat} {p q r s t:Stamp} (h:Plan m p q r s t) (n:nat) :
    Result m p q r s t n.
Proof.
  destruct (Nat.eq_dec n m) as [->|ne].
  - left. split. reflexivity. exact (at_peak_law h).
  - right. destruct (Nat.lt_ge_cases n 12) as [lo|hi].
    + left. split. exact lo. split. exact ne. split. exact (proj1 (proj2 (proj2 (proj2 h)))).
      apply cells_law. exact (proj2 (proj2 (proj2 (proj2 h))) n lo ne).
    + right. split. exact hi. exists (n-12)%nat.
      assert (u:n=(12+(n-12))%nat) by lia.
      split. exact u. split. rewrite <- (proj2 (decimal_law (n-12)%nat)),<-u. reflexivity.
      exact (tail_law h (n-12)%nat).
Qed.
