From Stdlib Require Import Arith Lia Bool List Sorting.Permutation.
Import ListNotations.
Require Import RunNames LineItems BlindTables SecondPeak Overlap Ends PeelBack OddGap Postage TallyBook Labels WhereFrom Twice Shadow Levels OneScale CloseMail RidgeGap SmallCuts Matches Dispatch Stamp ColorsByHand TwoStamps.

Definition Little : Row :=
push two (push two (push five (blank)))
.

Definition Large : Row :=
push two (push three (push five (blank)))
.

Definition Fifteen : Row :=
Side lit blank Little
.

Definition Seventeen : Row :=
Side lit blank Large
.

Definition Door : Row :=
push two (push two (push two (push three (push five (push five (push (times two four) (push (times two four) (push (times three three) (blank)))))))))
.

Definition OfficesLaw : Prop :=
both (Explains blank Little blank Fifteen)
  (both (Explains blank Large blank Seventeen)
    (both (eqN (Drawers blank Little) (times three five))
      (eqN (Drawers blank Large) seventeen)))
.

Definition MistakeLaw : Prop :=
both (deny (ExactMail blank Fifteen blank Seventeen))
  (both (Sends Slips one blank Fifteen blank Door lit)
    (both (Sends Fives two blank Seventeen blank Door lit)
          (Sends Fives two blank Fifteen blank Door lit)))
.

Definition CollisionLaw : Prop :=
deny (Guard Slips Fives)
.

Definition HoldLaw : Prop :=
allRows (fun u => allRows (fun v => implies (Possible u v)
  (deny (Sends Fives one u v blank Door lit))))
.

Definition FileLaw : Prop :=
allRows (fun u => allRows (fun v => implies (Possible u v)
  (implies (Sends Slips one u v blank Door lit) (ExactMail u v blank Fifteen))))
.

Definition StableLaw : Prop :=
both (Tagged Slips Fives two blank Seventeen blank Door lit lit)
 (Tagged Slips Fives one blank Fifteen blank Door lit off)
.

Theorem offices_law : OfficesLaw.
Proof.
  assert (a:Valid blank Little)by (apply valid_rows;try reflexivity;cbn;lia).
  assert (b:Valid blank Large)by (apply valid_rows;try reflexivity;cbn;lia).
  split;[exact (infer _ _ a)|]. split;[exact (infer _ _ b)|]. split;reflexivity.
Qed.

Theorem mistake_law : MistakeLaw.
Proof.
  assert (ne:~ExactMail blank Fifteen blank Seventeen)
    by (intro g;pose proof (Permutation_length (proj2 g));discriminate).
  assert (l:Trip 1 blank Fifteen blank Door).
  { exists 0,1. split;[apply Nat.le_refl|]. split;[apply same_law;reflexivity|].
    exists [3],[2]. split;[apply Nat.le_refl|]. split;[apply Nat.le_refl|].
    apply (proj1 (equality_law _ _)). reflexivity. }
  assert (k:Trip 2 blank Seventeen blank Door).
  { exists 0,2. split;[apply Nat.le_refl|]. split;[apply same_law;reflexivity|].
    exists [2],[3;4]. split;[change (1<=2);lia|]. split;[apply Nat.le_refl|].
    apply (proj1 (equality_law _ _)). reflexivity. }
  split;[exact ne|]. split;[split;[exact l|left;reflexivity]|].
  split;[split;[exact k|left;reflexivity]|]. split.
  - exact (trip_law 1 2 _ _ _ _ ltac:(unfold leN;lia) l).
  - right. exists 1. split;[reflexivity|exact l].
Qed.

Theorem collision_law : CollisionLaw.
Proof.
 intro h. destruct offices_law as [a [b _]]. destruct mistake_law as [ne [p [q _]]].
 apply ne. apply (h _ _ _ _ blank Door lit);[exists blank,Little|exists blank,Large|left|right];assumption.
Qed.

Theorem hold_law : HoldLaw.
Proof.
 intros u v h x. destruct offices_law as [a [b _]]. destruct mistake_law as [ne [_ [p q]]].
 assert (a1:Possible blank Fifteen)by (exists blank,Little;exact a).
 assert (a2:Possible blank Seventeen)by (exists blank,Large;exact b).
 destruct (five_law _ _ _ _ _ _ _ h a1 x q)as [r s].
 destruct (five_law _ _ _ _ _ _ _ h a2 x p)as [l k].
 apply ne. split;[exact (Permutation_trans (Permutation_sym r) l)|exact (Permutation_trans (Permutation_sym s) k)].
Qed.

Theorem file_law : FileLaw.
Proof.
 intros u v h x. pose proof (proj1 (proj2 mistake_law))as p.
 apply (slip_law _ _ _ _ blank Door lit h);[exists blank,Little;exact (proj1 offices_law)|exact x|].
 split;[exact (trip_law 1 2 _ _ _ _ ltac:(unfold leN;lia) (proj1 p))|left;reflexivity].
Qed.

Theorem stable_law : StableLaw.
Proof. destruct mistake_law as [_ [[l _] [[k _] _]]]. split;left;split;try assumption;left;reflexivity. Qed.
