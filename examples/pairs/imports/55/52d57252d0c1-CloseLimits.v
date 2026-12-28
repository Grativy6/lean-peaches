(* Join the two unconditional directions for each of the three limits. *)
From Stdlib Require Import Arith ZArith List Lia.
Require IntegerForms LocalSamples LocalExclusion AtLimits LiftRoots.
Require Import Partners.
Require QuarticPair SexticPair OcticPair Samples53 RealEstimate NinePairs CountWords.
Require NineLimits.
Open Scope nat_scope.

Theorem collide4 : collision lo4 6.
Proof.
  apply (CountWords.count lo4 3 6 2 eq_refl eq_refl Samples53.four).
  exact (RealEstimate.estimate lo4 2 6 eq_refl ltac:(cbn;lia) NinePairs.four_points).
Qed.
Theorem collide6 : collision lo6 9.
Proof.
  apply (CountWords.count lo6 5 9 3 eq_refl eq_refl Samples53.six).
  exact (RealEstimate.estimate lo6 3 9 eq_refl ltac:(cbn;lia) NinePairs.six_points).
Qed.
Theorem collide8 : collision lo8 12.
Proof.
  apply (CountWords.count lo8 7 12 4 eq_refl eq_refl Samples53.eight).
  exact (RealEstimate.estimate lo8 4 12 eq_refl ltac:(cbn;lia) NinePairs.eight_points).
Qed.

Theorem high4 n e (large:29<=e) :
    LocalSamples.f4 n <> (3*2^Z.of_nat e)%Z.
Proof.
  intro h. apply (QuarticPair.excludes collide4 n).
  exists (Z.of_nat e). split;[lia|now rewrite LiftRoots.at4].
Qed.
Theorem high6 n e (large:76<=e) :
    LocalSamples.f6 n <> (45*2^Z.of_nat e)%Z.
Proof.
  intro h. apply (SexticPair.excludes collide6 n).
  exists (Z.of_nat e). split;[lia|now rewrite LiftRoots.at6].
Qed.
Theorem high8 n e (large:108<=e) :
    LocalSamples.f8 n <> (315*2^Z.of_nat e)%Z.
Proof.
  intro h. apply (OcticPair.excludes collide8 n).
  exists (Z.of_nat e). split;[lia|now rewrite LiftRoots.at8].
Qed.

Theorem no_tail n k : ~NineLimits.tailCase n k.
Proof.
  intros [[a l]|[[a l]|[a l]]];unfold NineLimits.eqN in a;subst k.
  - exact (QuarticPair.excludes collide4 _ (AtLimits.first n l)).
  - exact (SexticPair.excludes collide6 _ (AtLimits.second n l)).
  - exact (OcticPair.excludes collide8 _ (AtLimits.third n l)).
Qed.

Theorem full n k (h:k<=9) : NineLimits.widthCost n k <-> NineLimits.expected n k.
Proof. exact (proj2 (NineLimits.obstruction_law n k h) (no_tail n k)). Qed.

Theorem original n k (lo:2<=k) (hi:k<=9) :
   NineLimits.widthCost n k <-> n=2*k+1 \/ (k=2 /\ n=90) \/ (k=3 /\ n=23).
Proof.
  rewrite (full n k hi).
  destruct k as [|[|[|[|k]]]];[lia|lia| | |];cbn [NineLimits.expected];lia.
Qed.
