From Stdlib Require Import ZArith Lia List Bool Arith MSets.MSetPositive.
Require FlatRoster DeeperRows RowScale.
Import ListNotations.
Require Import ResidueRow TurnsScreen LiftLabels LabelProgram.
Require Import AllExponents FiniteDivisors FixedDivisors SixDivisors AtEachEnd WrongSix.
Local Open Scope nat_scope.

Lemma express : Z.of_nat firstMod=basis.
Proof. unfold firstMod;apply Z2Nat.id;unfold basis;lia. Qed.
Lemma identity : firstMod=32*(9*(5*(7*(11*13)))).
Proof. apply Nat2Z.inj;rewrite express,!Nat2Z.inj_mul;easy. Qed.
Theorem compulsoryBase m : Nat.divide firstMod m <-> baseDiv m.
Proof. rewrite cast_div,express;easy. Qed.
Lemma stopped m h (hi:32<m) (ok:resolves m h) : Nat.divide firstMod m.
Proof. apply compulsoryBase;exact (necessary _ _ hi ok). Qed.
Lemma locked k : ~ resolves (R.common 16) k.
Proof.
  intro h. destruct (early 16 ltac:(lia)) as [a b].
  exact (b (necessary _ _ a h)).
Qed.
Lemma all_exp n b (eq:R.ways n 16=2^b) : original (b mod R.common 32).
Proof. exact (proj1 (proj2 certified) b (actual _ _ _ eq)). Qed.
Theorem realize_period n r (size:16<=n<=100) (w:n=16 \/ 32<=n) :
    (exists i b, R.ways i 16=2^b /\ b mod R.common n=r) <-> original r.
Proof.
  destruct w as [->|hi];[apply exact_residues;[exact (proj1 certified)|exact size16]|].
  destruct (exact32 n ltac:(lia)) as [cap [_ ok]]. exact (exact_residues _ _ ok cap).
Qed.
Lemma read_fixed m k (room:32<m) (clean:tight m) :
    (exists xs,fixed m xs /\ length xs<=k) <-> Nat.divide firstMod m /\ 11<=k.
Proof. rewrite compulsoryBase;apply price_fixed;easy. Qed.
Lemma read_fork m k (room:32<m) (clean:tight m) :
    (exists t,valid m t /\ depth t<=k) <-> Nat.divide firstMod m /\ 6<=k.
Proof. rewrite compulsoryBase;apply price_tree;easy. Qed.
Theorem through m (room:32<m) (clean:tight m) :
    (exists h,resolves m h) <-> Nat.divide firstMod m.
Proof.
  split;[intros [h g];exact (stopped _ _ room g)|].
  intro v. apply compulsoryBase in v. exists (cap six).
  exact (from_tree _ _ (adaptive _ clean v)).
Qed.
Theorem necessary_d m xs d (size:32<m) (ok:fixed m xs) (mem:In d eleven) : In d xs.
Proof. exact (compulsory _ _ size ok d mem). Qed.
Theorem necessary_q m T d (size:32<m) (ok:valid m T) (mem:In d firstSix) :
    In d (path 1 T).
Proof. exact (forced _ _ size ok d mem). Qed.
