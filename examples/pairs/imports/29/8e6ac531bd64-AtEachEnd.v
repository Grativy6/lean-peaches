From Stdlib Require Import ZArith Lia List Bool Arith MSets.MSetPositive.
Require FlatRoster DeeperRows RowScale.
Import ListNotations.
Require Import ResidueRow TurnsScreen LiftLabels LabelProgram.
Require Import AllExponents FiniteDivisors FixedDivisors SixDivisors.
Local Open Scope Z_scope.

(* Collect every intermediate LCM, checking that even a partial lift
   ends with the original labels. *)
Fixpoint periods (m:Z) (xs:list stage) := match xs with
 | []=>[m]
 | a::rest=>m::periods (m*fst a) rest end.
Fixpoint checkpoints (m:Z) (xs:list stage) := match xs with
 | []=>true
 | a::rest=>
    let w:= push (m,labels) a in
    if list_eq_dec Z.eq_dec (snd w) labels then
      (fst w =? m*fst a) && checkpoints (m*fst a) rest
    else false end.

Lemma proof_chain m xs y (ok:checkpoints m xs=true)
    (seeded:covers m labels) (mem:In y (periods m xs)) : covers y labels.
Proof.
  revert m ok seeded mem.
  induction xs as [|a xs IH];intros m H s [<-|r];try easy.
  cbn [checkpoints] in H.
  destruct (list_eq_dec Z.eq_dec (snd (push (m,labels) a)) labels) as [yes|no];[|discriminate].
  apply Bool.andb_true_iff in H. destruct H as [E K]. apply Z.eqb_eq in E.
  pose proof (walk (m,labels) [a] s) as W.
  change (covers (fst (push (m,labels) a)) (snd (push (m,labels) a))) in W.
  rewrite E,yes in W;exact (IH _ K W r).
Qed.
Lemma lifts : checkpoints middle to100=true.
Proof. vm_compute;reflexivity. Qed.

Definition useful (m:Z) := (32 <? m) && (m mod basis =? 0) &&
    existsb (Z.eqb m) (periods middle to100).
Definition blocked (m:Z) := (32 <? m) && negb (m mod basis =? 0).
Lemma late_table : forallb (fun k=>useful (zCommon k)) (seq 32 69)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma early_table : forallb (fun k=>blocked (zCommon k)) (seq 16 16)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma exact32 k (cap:(32<=k<=100)%nat) :
    (32<R.common k)%nat /\ baseDiv (R.common k) /\ tight (R.common k).
Proof.
  pose proof (proj1 (forallb_forall _ _) late_table k ltac:(apply in_seq;lia)) as T.
  unfold useful in T;rewrite <-cast_common,!Bool.andb_true_iff,Z.ltb_lt,Z.eqb_eq,existsb_exists in T.
  destruct T as [[hi dv] [z [m E]]]. apply Z.eqb_eq in E.
  split;[lia|split;[apply Z.mod_divide;[unfold basis;lia|easy]|]].
  exact (into_natural _ _ E (proof_chain _ _ _ lifts middle_pass m)).
Qed.
Lemma early k (cap:(16<=k<32)%nat) :
    (32<R.common k)%nat /\ ~baseDiv (R.common k).
Proof.
  pose proof (proj1 (forallb_forall _ _) early_table k ltac:(apply in_seq;lia)) as T.
  unfold blocked in T;rewrite <-cast_common,Bool.andb_true_iff,Z.ltb_lt,Bool.negb_true_iff,Z.eqb_neq in T.
  split;[lia|]. unfold baseDiv;rewrite <-Z.mod_divide by (unfold basis;lia);tauto.
Qed.
Lemma base_ok : covers basis labels.
Proof.
  exact (follows (base,labels) (firstn 1 to32) basis labels first_pass
    ltac:(vm_compute;reflexivity)).
Qed.
Local Open Scope nat_scope.
Definition firstMod := Z.to_nat basis.
Theorem first_works : exists T,valid firstMod T /\ depth T<=6.
Proof.
  assert (e:Z.of_nat firstMod=basis) by (unfold firstMod;apply Z2Nat.id;unfold basis;lia).
  assert (h:tight firstMod) by exact (into_natural _ _ e base_ok).
  exists six. split;[apply adaptive;[exact h|unfold baseDiv;rewrite e;apply Z.divide_refl]|].
  rewrite (proj1 table);easy.
Qed.
Lemma smallest m (hi:32<m) (ok:exists T,valid m T) : firstMod<=m.
Proof.
  destruct ok as [T h]. pose proof (necessary _ _ hi (from_tree _ _ h)) as B.
  unfold baseDiv in B. pose proof (Z.divide_pos_le basis (Z.of_nat m) ltac:(lia) B).
  unfold firstMod;lia.
Qed.

Theorem interval n k (cap:16<=n<=100) :
   ((exists T,valid (R.common n) T /\ depth T<=k) <-> 32<=n /\ 6<=k) /\
   ((exists xs,fixed (R.common n) xs /\ length xs<=k) <-> 32<=n /\ 11<=k).
Proof.
  destruct (le_dec 32 n) as [lo|lo].
  - destruct (exact32 n ltac:(lia)) as [b [d t]].
    rewrite (price_tree _ _ b t),(price_fixed _ _ b t). tauto.
  - destruct (early n ltac:(lia)) as [b d].
    split;split;try (intros [a _];lia).
    + intros [T [ok _]];exfalso;apply d;exact (necessary _ _ b (from_tree _ _ ok)).
    + intros [xs [ok _]];exfalso;apply d;exact (proj1 (fixed_bound _ _ b ok)).
Qed.
Print Assumptions interval.
