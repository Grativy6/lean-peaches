From Stdlib Require Import Arith Bool List Lia.
Require Import RunNames LineItems Shortest Interval Position.
Import ListNotations.

Definition allTickets := allLists nat.
Definition ticket (t:nat) (xs:list nat) : View := fun i=>nth i xs t.
Definition conflict (t n:nat) (d:Menu) (xs:list nat) :=
  forall i, i<n -> exists x, In x xs /\ x<t /\ Miss d i x.
Definition inOrder : View := fun i => i.
Definition triangle : Menu := fun i j => (j<?3) && negb (j+i=?2).
Definition plate := conflict 4 3 (Demo 2).
Definition welded := conflict 4 3 triangle.
Definition brief := conflict 3 2 TwoQuotes.

Definition ReviewLaw : Prop :=
allN (fun t => allN (fun n => allMenu (fun d => allTickets (fun xs =>
  iffP (conflict t n d xs) (deny (someN (fun i => both (ltN i n)
    (FitsView t (width xs) d (ticket t xs) i))))))))
.

Definition MinimumLaw : Prop :=
allN (fun t => allN (fun n => allN (fun k => allMenu (fun d => allMap (fun w =>
  implies (Minimum t n (successor k) d w) (Price (conflict t n d) (successor k)))))))
.

Definition InvoiceLaw : Prop :=
allN (fun t => allN (fun n => allN (fun k => allMenu (fun d => allMap (fun w =>
  implies (Minimum t n (successor k) d w) (allN (fun m => allN (fun b =>
    iffP (possible (conflict t n d) (conflict t n d) m (power b))
       (leN (Spaces m (successor k) (successor k)) (power b))))))))))
.

Definition DedicatedLaw : Prop :=
allN (fun k => allN (fun t => implies (ltN k t)
  (Minimum t (successor k) (successor k) (Demo k) inOrder)))
.

Definition TriangleLaw : Prop :=
Minimum four three two triangle inOrder
.

Definition WorkshopLaw : Prop :=
both (Price plate three) (both (Price welded two) (Price brief one))
.

Definition BuyerLaw : Prop :=
allN (fun m => allN (fun s => iffP (possible plate welded m s)
  (leN (Spaces m three two) s)))
.

Definition MistakeLaw : Prop :=
both (Essential three two two TwoQuotes Long)
  (both (possible brief brief three three) (deny (possible brief brief three two)))
.

Lemma seen_ticket t n d xs :
    conflict t n d xs <-> Exposes t n (length xs) d (ticket t xs).
Proof.
  split.
  - intros h i le. destruct (h i le)as [x [mem [lim bad]]].
    destruct (In_nth _ _ t mem)as [a [ok eq]].
    exists a. split. exact ok. unfold ticket. rewrite eq. exact (conj lim bad).
  - intros h i le. destruct (h i le) as [a [ok [lim bad]]].
    exists (ticket t xs a). split. apply nth_In. exact ok. exact (conj lim bad).
Qed.
Theorem review_law : ReviewLaw.
Proof.
  intros t n d xs.
  exact (iff_trans (seen_ticket t n d xs) (iff_sym (LineItems.view_law _ _ _ _ _))).
Qed.
Theorem minimum_law : MinimumLaw.
Proof.
  intros t n k d w h. split. change (1<=S k). lia.
  split.
  - intros xs ok. exact (proj2 h (length xs) _ (proj1 (seen_ticket t n d xs) ok)).
  - split.
    + exists t. intros xs ys includeRows ok i le.
      destruct (ok i le)as [x [mem [inRange bad]]].
      destruct (includeRows x mem)as [eq|good]. lia.
      exists x. auto.
    + exists (map w (seq 0 (S k))). split.
      * now rewrite length_map,length_seq.
      * intros i le. destruct (proj1 h i le) as [a [lim [hit bad]]].
        exists (w a). split.
        apply in_map. apply in_seq. change (a<S k)in lim. lia.
        exact (conj hit bad).
Qed.
Theorem invoice_law : InvoiceLaw.
Proof.
  intros t n k d w h m b. pose proof (minimum_law t n k d w h)as p.
  exact (width_law _ _ _ _ _ p p m b).
Qed.

Theorem dedicated_law : DedicatedLaw.
Proof.
  intros k t lim. apply (proj2 (Shortest.positive_law _ _ _ _ _)). split.
  - intros i hi. change (i<S k)in hi.
    exists i. split. exact hi. split. change (k<t)in lim. change(i<t). lia.
    change ((Nat.min i k=?i)=true). apply Nat.eqb_eq. apply Nat.min_l. lia.
  - apply (proj2 (Shortest.start_law _ _ _ _)).
    exact (proj1 (LineItems.build_law t (S k) k lim (Nat.lt_succ_diag_r _))).
Qed.

Theorem triangle_law : TriangleLaw.
Proof.
  apply (proj2 (Shortest.positive_law 4 3 1 _ _)). split.
  - intros i hi. change (i<3)in hi.
    destruct i as [|[|[|i]]].
    + exists 0. split. apply Nat.lt_0_succ. split. apply Nat.lt_0_succ. reflexivity.
    + exists 0. split. apply Nat.lt_0_succ. split. apply Nat.lt_0_succ. reflexivity.
    + exists 1. split. apply Nat.lt_succ_diag_r. split. change (1<4). lia. reflexivity.
    + lia.
  - apply (proj2 (Shortest.start_law _ _ _ _)). intro w.
    exists (2-w 0). split. change (2-w 0<3). lia.
    intros i hi _. change (i<1) in hi. assert (i=0) by lia. subst i.
    change ((w 0<?3) && negb (w 0 + (2-w 0) =? 2)=false).
    destruct (w 0<?3)eqn:e.
    + apply Nat.ltb_lt in e. replace (w 0+(2-w 0))with 2 by lia. reflexivity.
    + reflexivity.
Qed.
Theorem workshop_law : WorkshopLaw.
Proof.
  split. exact (minimum_law 4 3 2 _ _ (dedicated_law 2 4 ltac:(change (2<4);lia))).
  split. exact (minimum_law 4 3 1 _ _ triangle_law).
  exact (minimum_law 3 2 0 _ _ (proj1 (proj2 Shortest.control_law))).
Qed.
Theorem buyer_law : BuyerLaw.
Proof.
  intros m s. exact (stamp_law _ _ _ _ _ (proj1 workshop_law) (proj1 (proj2 workshop_law)) m s).
Qed.
Theorem mistake_law : MistakeLaw.
Proof.
  pose proof (proj2 (proj2 workshop_law)) as p.
  split. exact (proj1 Shortest.control_law). split.
  - exact (proj2 (stamp_law _ _ _ _ _ p p 3 3) (Nat.le_refl 3)).
  - intro h. pose proof (proj1 (stamp_law _ _ _ _ _ p p 3 2) h) as l.
    change (3<=2)in l. lia.
Qed.
