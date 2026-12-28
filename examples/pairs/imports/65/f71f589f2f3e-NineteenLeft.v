From Stdlib Require Import List ZArith Arith Bool Lia.
Require Import ResidueRow TurnsScreen LiftLabels LabelProgram AllExponents.
Import ListNotations.
Require Import CutoffSteps LastTurns JoinPrefix.
Local Open Scope nat_scope.
Require Import CommonWitness.

Definition bigLabel := Z.to_nat lifted.
Definition extraAt k := bigLabel mod R.common k.
Definition ok k := 71<=k<=82.
Local Open Scope Z_scope.
Lemma ends i (hi:ok i) :
   32<Z.of_nat (R.common i) /\ (m71|Z.of_nat (R.common i)) /\
      (Z.of_nat (R.common i)|m81).
Proof.
  assert (test:forallb (fun k=> (32<?zCommon k) && (zCommon k mod m71=?0) &&
          (m81 mod zCommon k=?0)) (seq 71 12)=true) by (vm_compute;reflexivity).
  pose proof (proj1 (forallb_forall _ _) test i ltac:(unfold ok in hi;apply in_seq;lia)) as H.
  cbv beta in H. rewrite <-cast_common,!andb_true_iff,Z.ltb_lt,!Z.eqb_eq in H.
  split;[lia|split;apply Z.mod_divide;unfold m71 in *;lia].
Qed.
Lemma mixed b : In b (snd before) -> (b<=16 \/ b=32) \/ b=lifted.
Proof.
  cbn [snd before].
  intros m;apply in_app_or in m. destruct m as [m|m].
  - apply in_map_iff in m. destruct m as [k [<- h]]. apply in_seq in h;lia.
  - cbn [In] in m;intuition congruence.
Qed.
Lemma base_drop : lifted mod m71=extra.
Proof. vm_compute;reflexivity. Qed.
Lemma obstruction : exists n b,fits prior n b /\ Z.of_nat b mod m81=lifted.
Proof.
  destruct witness as [n [b [h e]]]. exists n,b;split;[exact h|].
  destruct (mixed _ (proj2 remain n b h)) as [old|y];[|easy].
  cbn [fst before] in old.
  assert (dv:(m71|m81)) by (apply Z.mod_divide;[unfold m71;lia|vm_compute;reflexivity]).
  pose proof (Z.mod_mod_divide (Z.of_nat b) _ _ dv) as z.
  rewrite e in z. rewrite Z.mod_small in z by
    (pose proof (Z.mod_pos_bound (Z.of_nat b) m81 ltac:(unfold m81;lia));unfold m71;lia).
  unfold extra,m70 in z;lia.
Qed.
Lemma excluded k (h:ok k) : ~original (extraAt k).
Proof.
  unfold extraAt,original. destruct (ends k h) as [lo [dv _]].
  assert (A:Z.of_nat bigLabel=lifted) by (unfold bigLabel;apply Z2Nat.id;unfold lifted;lia).
  pose proof (Z.mod_mod_divide (Z.of_nat bigLabel) _ _ dv) as X.
  rewrite <-Nat2Z.inj_mod,A,base_drop in X.
  intro supp. rewrite Z.mod_small in X by (unfold m71;lia).
  unfold extra,m70 in X;lia.
Qed.
Lemma reduce b k (h:ok k) :
   (Z.of_nat b mod m81<=16 \/ Z.of_nat b mod m81=32) -> original (b mod R.common k).
Proof.
  intro R0. destruct (ends k h) as [lo [_ dv]].
  pose proof (Z.mod_mod_divide (Z.of_nat b) _ _ dv) as X.
  rewrite Z.mod_small in X by
     (pose proof (Z.mod_pos_bound (Z.of_nat b) m81 ltac:(unfold m81;lia));lia).
  rewrite <-Nat2Z.inj_mod in X. unfold original;lia.
Qed.
Lemma lift_label b k (h:ok k) (hit:Z.of_nat b mod m81=lifted) :
    (b mod R.common k)%nat=extraAt k.
Proof.
  destruct (ends k h) as [_ [_ dv]].
  unfold extraAt,bigLabel. apply Nat2Z.inj;rewrite !Nat2Z.inj_mod,Z2Nat.id by (unfold lifted;lia).
  rewrite <-hit. symmetry;exact (Z.mod_mod_divide _ _ _ dv).
Qed.
Local Open Scope nat_scope.
Lemma seed_returns k r Q (h:ok k) (a:original r) : reaches Q (R.common k) r.
Proof.
  exists (seed r),r. split.
  - intros p pr l u;rewrite (at_seed _ a);easy.
  - apply Nat.mod_small. pose proof (proj1 (ends k h));unfold original in a;lia.
Qed.
Theorem nineteen k r (h:ok k) :
    reaches prior (R.common k) r <-> original r \/ r=extraAt k.
Proof.
  split.
  - intros [n [b [pass <-]]].
    destruct (mixed _ (proj2 remain n b pass));[left;apply reduce|right;apply lift_label];easy.
  - intros [old| ->];[apply seed_returns;easy|].
    destruct obstruction as [n [b [pass eq]]]. exists n,b;split;[easy|apply lift_label;easy].
Qed.
Lemma after k (h:ok k) : forces cutoff (R.common k).
Proof.
  intros n b pass. apply reduce;[easy|].
  pose proof (proj2 finish n b pass) as m.
  change (In (Z.of_nat b mod m81)%Z labels) in m.
  cbn [labels In] in m. intuition lia.
Qed.
Theorem eighteen k r (h:ok k) :
    reaches cutoff (R.common k) r <-> original r.
Proof.
  split;[intros [n [b [pass <-]]];exact (after k h n b pass)|apply seed_returns;easy].
Qed.
Theorem price k Q (h:ok k) : forces Q (R.common k) <-> cutoff<=Q.
Proof.
  split.
  - intro guard. destruct (le_dec cutoff Q) as [b|b];[exact b|].
    exfalso;apply (excluded k h).
    destruct (proj2 (nineteen k (extraAt k) h) (or_intror eq_refl)) as [n [v [pass eq]]].
    rewrite <-eq. apply (guard n v). exact (down prior Q n v pass ltac:(rewrite adjacent in b;lia)).
  - intros cap n b pass. exact (after k h _ _ (down _ _ _ _ pass cap)).
Qed.
