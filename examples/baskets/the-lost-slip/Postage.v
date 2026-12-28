From Stdlib Require Import Arith Lia Bool List Sorting.Permutation.
Import ListNotations.
Require Import RunNames LineItems BlindTables SecondPeak Overlap Ends PeelBack OddGap.

Definition Anchor : nat -> nat -> Prop :=
fun a b => both (leN a two) (both (leN b two)
  (either (leN a one) (eqN b zero)))
.

Definition ExactMail : Row -> Row -> Row -> Row -> Prop :=
fun u v w t => both (sameBag u w) (sameBag v t)
.

Definition Rival : nat -> nat -> Prop :=
fun a b => someRow (fun u => someRow (fun v => someRow (fun w => someRow (fun t => someRow (fun p => someRow (fun q => both (Possible u v) (both (Possible w t)
  (both (deny (ExactMail u v w t))
    (both (Trip a u v p q) (Trip b w t p q))))))))))
.

Definition Loss : nat -> Row -> Row -> Row -> Row -> Prop :=
fun k u v w t => someRow (fun p => someRow (fun q =>
  both (leN (addN (total p) (total q)) k)
    (both (sameBag u (unite w p)) (sameBag v (unite t q)))))
.

Definition SixTwos : Row :=
push two (push two (push two (push two (push two (push two (blank))))))
.

Definition AfterOne : Row :=
push two (push two (push two (push two (push two (push three (blank))))))
.

Definition AfterTwo : Row :=
push two (push two (push two (push two (push three (push three (blank))))))
.

Definition NewPeak : Row :=
push two (push two (push two (push two (push three (push four (push three (blank)))))))
.

Definition Stem : Row :=
push two (push two (push two (push two (blank))))
.

Definition ReorderLaw : Prop :=
allN (fun k => allRows (fun u => allRows (fun v => allRows (fun w => allRows (fun t => implies (Near k u v)
  (implies (sameBag u w) (implies (sameBag v t) (Near k w t))))))))
.

Definition AnchorLaw : Prop :=
allN (fun a => allN (fun b => allRows (fun r => allRows (fun s => allRows (fun i1 => allRows (fun i2 => allRows (fun u => allRows (fun v => allRows (fun w => allRows (fun t => implies (Anchor a b)
  (implies (Explains r s u v) (implies (Explains i1 i2 w t)
    (implies (Near a u w) (implies (Near b v t)
     (both (sameBag r i1) (sameBag s i2))))))))))))))))
.

Definition DistanceLaw : Prop :=
allRows (fun u => allRows (fun v => allRows (fun w => allRows (fun t => implies (Possible u v) (implies (Possible w t)
  (implies (Trip two u v w t) (ExactMail u v w t)))))))
.

Definition TripLaw : Prop :=
allN (fun k => allN (fun d => allRows (fun u => allRows (fun v => allRows (fun w => allRows (fun t => implies (leN k d) (implies (Trip k u v w t) (Trip d u v w t))))))))
.

Definition UniqueLaw : Prop :=
allRows (fun r => allRows (fun s => allRows (fun i1 => allRows (fun i2 => allRows (fun u => allRows (fun v => allRows (fun w => allRows (fun t => allRows (fun p => allRows (fun q => implies (Explains r s u v) (implies (Explains i1 i2 w t)
  (implies (Trip one u v p q) (implies (Trip one w t p q)
    (both (sameBag r i1) (sameBag s i2)))))))))))))))
.

Definition WitnessLaw : Prop :=
both (Possible blank SixTwos) (both (Possible blank NewPeak)
  (both (deny (ExactMail blank SixTwos blank NewPeak))
    (both (Trip one blank SixTwos blank AfterOne)
      (both (Trip one blank AfterOne blank AfterTwo)
        (Trip one blank AfterTwo blank NewPeak)))))
.

Definition SharpLaw : Prop :=
allN (fun a => allN (fun b => iffP (Rival a b) (leN three (addN a b))))
.

Definition EraseLaw : Prop :=
allN (fun k => allRows (fun u => allRows (fun v => allRows (fun w => allRows (fun t => implies (Loss k u v w t) (Trip k u v w t))))))
.

Theorem reorder_law : ReorderLaw.
Proof.
  intros k u v w t [p [q [l [r h]]]] s e. exists p,q.
  split;[exact l|]. split;[exact r|]. eapply Permutation_trans.
  - apply Permutation_app_tail. exact (Permutation_sym s).
  - eapply Permutation_trans;[exact h|]. now apply Permutation_app_tail.
Qed.

Lemma odd_keep r s (h:Valid r s) : Keep true s=1.
Proof.
  pose proof (proj2 (proj2 (proj2 h))) as p.
  change ((length s mod 2 =? 1)=true) in p. apply Nat.eqb_eq in p.
  change (length s-2*(length s/2)=1). pose proof (Nat.div_mod (length s) 2 ltac:(lia)). lia.
Qed.

Theorem anchor_law : AnchorLaw.
Proof.
  intros a b r s i j u v w t [l [g alt]] [h [f k]] [d [z y]] p q.
  destruct (width_law _ _ h) as [hr hs]. destruct (width_law _ _ d) as [hi hj].
  pose proof (reorder_law _ _ _ _ _ p f z) as lf.
  pose proof (reorder_law _ _ _ _ _ q k y) as rt.
  assert (e:timesAll r=timesAll i).
  { destruct alt as [x|x].
    - exact (near_scale_law _ _ hr hi (higher_law _ _ _ _ x lf)).
    - change (b=0) in x. subst b.
      pose proof (proj1 (equal_law _ _) q) as c.
      pose proof (proj1 (necessity_law r s v (conj h k))) as m.
      pose proof (proj1 (necessity_law i j v (conj d (Permutation_trans c y)))) as n.
      exact (eq_trans m (eq_sym n)). }
  rewrite <- e in hi,hj,lf,rt.
  split.
  - exact (first_law _ _ _ hr hi e (higher_law _ _ _ _ l lf)).
  - exact (second_bag_law _ _ _ hs hj (eq_trans (odd_keep _ _ h) (eq_sym (odd_keep _ _ d)))
       (higher_law _ _ _ _ g rt)).
Qed.

Lemma affordable a b (e:a+b<=2) : Anchor a b.
Proof. change (a<=2 /\ b<=2 /\ (a<=1 \/ b=0)). lia. Qed.

Theorem distance_law : DistanceLaw.
Proof.
  intros u v w t [r [s h]] [i [j d]] [a [b [e [p q]]]].
  destruct (anchor_law _ _ _ _ _ _ _ _ _ _ (affordable a b e) h d p q) as [x y].
  pose proof (transport_law _ _ _ _ _ _ h x y) as g.
  destruct g as [_ [l m]]. destruct d as [_ [f k]].
  split;[exact (Permutation_trans l (Permutation_sym f))|exact (Permutation_trans m (Permutation_sym k))].
Qed.

Theorem trip_law : TripLaw.
Proof.
  intros k d u v w t h [a [b [e [x y]]]].
  exists a,b. split;[exact (Nat.le_trans _ _ _ e h)|]. split;assumption.
Qed.

Theorem unique_law : UniqueLaw.
Proof.
  intros r s i j u v w t p q h d l g.
  destruct (round_law _ _ _ _ _ _ _ _ l (back_law _ _ _ _ _ g)) as [a [b [e [x y]]]].
  exact (anchor_law _ _ _ _ _ _ _ _ _ _ (affordable a b e) h d x y).
Qed.

Theorem witness_law : WitnessLaw.
Proof.
  assert (h:Possible blank SixTwos) by (apply (proj1 (exact_law _ _));reflexivity).
  assert (d:Possible blank NewPeak) by (apply (proj1 (exact_law _ _));reflexivity).
  split;[exact h|]. split;[exact d|]. split.
  - intro p. pose proof (Permutation_length (proj2 p)). discriminate.
  - split;[|split];exists 0,1;split;[apply Nat.le_refl| |apply Nat.le_refl| |apply Nat.le_refl| ];
    split;try apply (same_law _ _ _ (Permutation_refl _)).
    + exists [3],[2]. split;[apply Nat.le_refl|]. split;[apply Nat.le_refl|].
      apply (proj1 (equality_law _ _)). reflexivity.
    + exists [3],[2]. split;[apply Nat.le_refl|]. split;[apply Nat.le_refl|].
      apply (proj1 (equality_law _ _)). reflexivity.
    + exists [4],[]. split;[apply Nat.le_refl|]. split;[apply Nat.le_0_l|].
      apply (proj1 (equality_law _ _)). reflexivity.
Qed.

Theorem sharp_law : SharpLaw.
Proof.
  intros a b. change (Rival a b <-> 3<=a+b). split.
  - intros [u [v [w [t [p [q [h [d [ne [x y]]]]]]]]]].
    pose proof (round_law _ _ _ _ _ _ _ _ x (back_law _ _ _ _ _ y)) as m.
    assert (f:~a+b<=2) by (intro e;exact (ne (distance_law _ _ _ _ h d (trip_law _ _ _ _ _ _ e m)))).
    lia.
  - intro enough. destruct witness_law as [h [d [ne [x [y z]]]]].
    pose proof (round_law _ _ _ _ _ _ _ _ x y) as xy.
    pose proof (round_law _ _ _ _ _ _ _ _ y z) as yz.
    pose proof (round_law _ _ _ _ _ _ _ _ xy z) as xyz.
    assert (stay:forall v,Trip 0 blank v blank v).
    { intro v. exists 0,0. split;[apply Nat.le_refl|]. split;apply same_law;reflexivity. }
    exists blank,SixTwos,blank,NewPeak,blank.
    assert (a=0 \/ a=1 \/ a=2 \/ 3<=a) by lia.
    destruct H as [a0 | [a1 | [a2 | a3]]].
    + exists SixTwos. split;[exact h|]. split;[exact d|]. split;[exact ne|]. split.
      * exact (trip_law 0 a _ _ _ _ (Nat.le_0_l _) (stay _)).
      * exact (trip_law 3 b _ _ _ _ ltac:(change (3<=b);lia) (back_law _ _ _ _ _ xyz)).
    + exists AfterOne. split;[exact h|]. split;[exact d|]. split;[exact ne|]. split.
      * exact (trip_law 1 a _ _ _ _ ltac:(change (1<=a);lia) x).
      * exact (trip_law 2 b _ _ _ _ ltac:(change (2<=b);lia) (back_law _ _ _ _ _ yz)).
    + exists AfterTwo. split;[exact h|]. split;[exact d|]. split;[exact ne|]. split.
      * exact (trip_law 2 a _ _ _ _ ltac:(change (2<=a);lia) xy).
      * exact (trip_law 1 b _ _ _ _ ltac:(change (1<=b);lia) (back_law _ _ _ _ _ z)).
    + exists NewPeak. split;[exact h|]. split;[exact d|]. split;[exact ne|]. split.
      * exact (trip_law 3 a _ _ _ _ a3 xyz).
      * exact (trip_law 0 b _ _ _ _ (Nat.le_0_l _) (stay _)).
Qed.

Theorem erase_law : EraseLaw.
Proof.
  intros k u v w t [p [q [e [f g]]]].
  exists (length p),(length q). split;[exact e|]. split.
  - exists [],p. split;[apply Nat.le_0_l|]. split;[apply Nat.le_refl|]. unfold unite. now rewrite app_nil_r.
  - exists [],q. split;[apply Nat.le_0_l|]. split;[apply Nat.le_refl|]. unfold unite. now rewrite app_nil_r.
Qed.
