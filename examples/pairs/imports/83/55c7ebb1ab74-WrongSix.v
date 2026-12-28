From Stdlib Require Import ZArith Lia List Bool Arith MSets.MSetPositive.
Require FlatRoster DeeperRows RowScale.
Import ListNotations.
Require Import ResidueRow TurnsScreen LiftLabels LabelProgram.
Require Import AllExponents FiniteDivisors FixedDivisors SixDivisors AtEachEnd.
Local Open Scope nat_scope.

Definition same x y h := forall d,d<=h -> (Nat.divide d x <-> Nat.divide d y).
Definition sample := R.common 16 + 32.
Lemma sample_value : Z.of_nat sample=720752%Z.
Proof. unfold sample;rewrite Nat2Z.inj_add,(proj1 exactPeriods);easy. Qed.

Lemma query_z a d : asks a d=(Z.of_nat a mod Z.of_nat d =? 0)%Z.
Proof.
  unfold asks;rewrite <-Nat2Z.inj_mod.
  destruct (Nat.eqb_spec (a mod d) 0);[rewrite e;easy|symmetry;apply Z.eqb_neq;lia].
Qed.
Definition alike (d:nat) :=
  Bool.eqb (asks 16 d) ((720752 mod Z.of_nat d =? 0)%Z).
Lemma aligned d : alike d=true <-> (Nat.divide d 16 <-> Nat.divide d sample).
Proof.
  unfold alike. rewrite Bool.eqb_true_iff,<-sample_value,<-query_z,same_query;easy.
Qed.
Lemma last_tie : same 16 sample 106 /\ ~(Nat.divide 107 16 <-> Nat.divide 107 sample).
Proof.
  assert (u:forallb alike (seq 0 107)=true) by (vm_compute;easy).
  split.
  - intros d a;apply aligned. apply (proj1 (forallb_forall _ _) u d). apply in_seq;lia.
  - rewrite <-aligned;vm_compute;discriminate.
Qed.

Lemma size16 : 32<R.common 16.
Proof. exact (proj1 (early 16 ltac:(lia))). Qed.
Theorem trouble : observed (R.common 16) 16 /\ observed (R.common 16) sample /\
    16 mod R.common 16=16 /\ sample mod R.common 16=32 /\
    answer 16 six=16 /\ answer sample six=16.
Proof.
  pose proof size16 as big.
  assert (X:16 mod R.common 16=16) by (apply Nat.mod_small;lia).
  assert (Y:sample mod R.common 16=32).
  { unfold sample;rewrite Nat.add_comm. replace (R.common 16) with (1*R.common 16) at 1 by lia.
    rewrite Nat.Div0.mod_add;apply Nat.mod_small;easy. }
  assert (K:answer 16 six=16) by (vm_compute;reflexivity).
  split;[apply visible;[exact big|rewrite X;left;lia]|].
  split;[apply visible;[exact big|rewrite Y;right;reflexivity]|].
  split;[exact X|split;[exact Y|split;[exact K|]]].
  transitivity (answer 16 six);[|exact K]. symmetry. apply follow.
  intros d m. apply same_query,(proj1 last_tie).
  pose proof (proj2 (track 16 six) d m) as h.
  assert (r:cap six<=106) by (vm_compute;lia). exact (Nat.le_trans _ _ _ h r).
Qed.
Theorem fake : answer 17 six=1 /\ ~observed (R.common 100) 17.
Proof.
  split;[vm_compute;reflexivity|].
  intro bad;pose proof (proj2 (proj2 certified) 17 bad) as E.
  pose proof (proj1 (exact32 100 ltac:(lia))) as gt.
  rewrite Nat.mod_small in E by lia. unfold original in E;lia.
Qed.
Theorem valid_six : valid (R.common 100) six.
Proof. destruct (exact32 100 ltac:(lia)) as [h [p t]]. exact (adaptive _ t p). Qed.
Theorem enough_list : fixed (R.common 100) eleven.
Proof. destruct (exact32 100 ltac:(lia)) as [h [p t]]. exact (enough _ t p). Qed.

Theorem five_fails T : valid (R.common 100) T -> 6<=depth T.
Proof.
  intro ok. destruct (exact32 100 ltac:(lia)) as [h [p t]].
  apply (proj2 (proj1 (price_tree _ _ h t) (ex_intro _ T (conj ok (Nat.le_refl _))))).
Qed.
Theorem list_lower xs : fixed (R.common 100) xs -> 11<=length xs.
Proof. intro ok;exact (proj2 (fixed_bound _ _ (proj1 (exact32 100 ltac:(lia))) ok)). Qed.
