From Stdlib Require Import Arith Lia Bool List Sorting.Permutation.
Import ListNotations.
Require Import RunNames LineItems BlindTables SecondPeak Overlap Ends PeelBack OddGap Postage TallyBook.

Definition Fewer : nat -> Row -> Row -> Prop :=
fun k u w => someRow (fun p => both (leN (total p) k)
   (sameBag u (unite w p)))
.

Definition Unclear : nat -> Prop :=
fun k => someN (fun a => someN (fun b =>
  someRow (fun u => someRow (fun v => someRow (fun w => someRow (fun t =>
   someRow (fun p => someRow (fun q =>
    both (leN (addN a b) k)
      (both (Possible u v) (both (Possible w t)
        (both (deny (ExactMail u v w t))
          (both (Fewer a u p) (both (Fewer a w p)
            (both (Fewer b v q) (Fewer b t q)))))))))))))))
.

Definition CommonLaw : Prop :=
allN (fun k => allRows (fun u => allRows (fun w => allRows (fun p => implies (Fewer k u p) (implies (Fewer k w p) (Near k u w))))))
.

Definition StampedLaw : Prop :=
allN (fun k => iffP (Unclear k) (leN three k))
.

Definition WithoutLaw : Prop :=
both (RangeOK lit one Wings)
  (both (RangeOK lit one (push two Wings))
    (both (Near two (Sheet lit one Wings) (Sheet lit one (push two Wings)))
       (deny (sameBag Wings (push two Wings)))))
.

Theorem common_law : CommonLaw.
Proof.
 intros k u w p [a [la x]] [b [lb y]].
 exists b,a. split;[exact lb|]. split;[exact la|].
 apply (proj2 (Permutation_count_occ Nat.eq_dec _ _)). intro z.
 unfold unite. rewrite !count_occ_app.
 rewrite (proj1 (Permutation_count_occ Nat.eq_dec _ _) x z),
   (proj1 (Permutation_count_occ Nat.eq_dec _ _) y z).
 unfold unite. rewrite !count_occ_app. lia.
Qed.

Theorem stamped_law : StampedLaw.
Proof.
 intros k. change (Unclear k <-> 3<=k). split.
 - intros [a [b [u [v [w [t [p [q [h [f [g [ne [i [j [l m]]]]]]]]]]]]]]].
   assert (s:~a+b<=2).
   { intro ab. apply ne. apply (distance_law _ _ _ _ f g).
     exists a,b. split;[exact ab|]. split;[exact (common_law _ _ _ _ i j)|exact (common_law _ _ _ _ l m)]. }
   change (a+b<=k) in h. lia.
 - intro h. destruct witness_law as [f [g [ne _]]].
   exists 0,3,blank,SixTwos,blank,NewPeak,blank,Stem.
   split;[exact h|]. split;[exact f|]. split;[exact g|]. split;[exact ne|].
   split;[exists [];split;[apply Nat.le_refl|apply Permutation_refl]|].
   split;[exists [];split;[apply Nat.le_refl|apply Permutation_refl]|].
   split.
   + exists [2;2]. split;[change (2<=3);lia|apply Permutation_refl].
   + exists [3;4;3]. split;[apply Nat.le_refl|apply Permutation_refl].
Qed.

Theorem without_law : WithoutLaw.
Proof.
 assert (p:RangeOK lit one Wings).
 { split;[change (0<1);lia|]. intros a ha. cbn in ha.
   assert (a=2) by intuition. subst a. split;[apply Nat.le_refl|intro e;discriminate]. }
 split;[exact p|]. split.
 - split;[exact (proj1 p)|]. intros a [<- | h];[split;[apply Nat.le_refl|intro e;discriminate]|apply (proj2 p);exact h].
 - split.
   + exists [2;2],[]. split;[apply Nat.le_refl|]. split;[apply Nat.le_0_l|apply Permutation_refl].
   + intro e. pose proof (Permutation_length e). discriminate.
Qed.
