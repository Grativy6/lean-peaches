From Stdlib Require Import Arith Lia Bool List Sorting.Permutation.
Import ListNotations.
Require Import RunNames LineItems BlindTables SecondPeak Overlap Ends PeelBack OddGap Postage TallyBook Labels WhereFrom Twice Shadow Levels OneScale CloseMail RidgeGap SmallCuts Matches.

Definition Replace : nat -> Row -> Row -> Prop :=
fun a r t => someRow (fun s =>
  both (sameBag r (push three s)) (sameBag t (push a s)))
.

Definition Between : Row -> Row -> Prop :=
fun v w => someRow (fun p => both (Near one v p) (Near two w p))
.

Definition Street : Row -> Row -> Row -> Row -> Prop :=
fun r s i1 i2 => both (sameBag r i1) (either (StepTo s i2) (StepTo i2 s))
.

Definition PairRoute : Row -> Row -> Row -> Row -> Prop :=
fun u v w t => both (Trip three u v w t) (deny (ExactMail u v w t))
.

Definition ReplacementLaw : Prop :=
allN (fun a => allRows (fun r => allRows (fun t => implies (neN a three) (iffP (Turn a three r t) (Replace a r t)))))
.

Definition UnequalLaw : Prop :=
allRows (fun r => allRows (fun t => implies (StepTo r t) (deny (sameBag r t))))
.

Definition AppendLaw : Prop :=
allN (fun k => allRows (fun v => allRows (fun w => allRows (fun u => implies (Near k v w) (Near k (unite v u) (unite w u))))))
.

Definition TouchLaw : Prop :=
allN (fun m => allRows (fun r => allRows (fun t => implies (StepTo r t) (Between (Second m r) (Second m t)))))
.

Definition RoadLaw : Prop :=
allRows (fun r => allRows (fun s => allRows (fun i1 => allRows (fun i2 => allRows (fun u => allRows (fun v => allRows (fun w => allRows (fun t => implies (Explains r s u v) (implies (Explains i1 i2 w t)
  (implies (Trip three u v w t) (both (sameBag r i1) (Shape s i2))))))))))))
.

Definition EdgeLaw : Prop :=
allRows (fun r => allRows (fun s => allRows (fun i1 => allRows (fun i2 => allRows (fun u => allRows (fun v => allRows (fun w => allRows (fun t => implies (Explains r s u v) (implies (Explains i1 i2 w t)
  (iffP (PairRoute u v w t) (Street r s i1 i2)))))))))))
.

Theorem replacement_law : ReplacementLaw.
Proof.
  intros a r t ne. change (a<>3) in ne. split.
  - intro e. change (sameBag (a::r) (3::t))in e.
    assert (h:In 3 r).
    { destruct (Permutation_in 3 (Permutation_sym e) (in_eq _ _));[contradiction|assumption]. }
    pose proof (cut_step _ _ h)as p. exists (eraseOne 3 r). split;[exact p|].
    apply Permutation_cons_inv with 3. eapply Permutation_trans;[exact (Permutation_sym e)|].
    eapply Permutation_trans;[apply perm_skip;exact p|]. apply perm_swap.
  - intros [s [p q]]. eapply Permutation_trans;[apply perm_skip;exact p|].
    eapply Permutation_trans;[|apply perm_skip;exact (Permutation_sym q)]. apply perm_swap.
Qed.

Lemma one_three r t (h:StepTo r t) : hits r 3=hits t 3+1.
Proof.
  destruct h as [h|h].
  - destruct (proj1 (replacement_law 2 r t ltac:(discriminate)) h) as [s [p q]].
    unfold hits. rewrite (proj1 (Permutation_count_occ Nat.eq_dec _ _) p 3),
      (proj1 (Permutation_count_occ Nat.eq_dec _ _) q 3). cbn. lia.
  - destruct (proj1 (replacement_law 4 r t ltac:(discriminate)) h) as [s [p q]].
    unfold hits. rewrite (proj1 (Permutation_count_occ Nat.eq_dec _ _) p 3),
      (proj1 (Permutation_count_occ Nat.eq_dec _ _) q 3). cbn. lia.
Qed.

Theorem unequal_law : UnequalLaw.
Proof.
  intros r t h p. pose proof (one_three _ _ h).
  assert (hits r 3=hits t 3) by exact (proj1 (Permutation_count_occ Nat.eq_dec _ _) p 3). lia.
Qed.

Theorem append_law : AppendLaw.
Proof.
  intros k v w u [p [q [x [y h]]]]. exists p,q.
  split;[exact x|]. split;[exact y|]. apply (proj2 (Permutation_count_occ Nat.eq_dec _ _)). intro n.
  pose proof (offset _ _ _ _ h n)as e. unfold hits in e. unfold unite. rewrite !count_occ_app. lia.
Qed.

Lemma prefix_near k u v (h:Near k u v) x : Near k (x::u) (x::v).
Proof.
  exact (reorder_law _ _ _ _ _ (append_law _ _ _ [x] h) (Permutation_app_comm u [x]) (Permutation_app_comm v [x])).
Qed.

Lemma short_near k u v (l:length u<=k) (r:length v<=k) : Near k u v.
Proof. exists v,u. split;[exact r|]. split;[exact l|]. apply Permutation_app_comm. Qed.

Lemma part_between m a (c:a=2 \/ a=4) : Between (Strip true m 3) (Strip true m a).
Proof.
  destruct c as [-> | ->].
  - exists [m*3;m*4;m*2]. split.
    + change (Near 1 [m*3;m*4;m*3] [m*3;m*4;m*2]). apply prefix_near,prefix_near,short_near;cbn;lia.
    + exact (append_law 2 _ _ [m*2] (short_near 2 [m*2] [m*3;m*4] ltac:(cbn;lia) ltac:(cbn;lia))).
  - exists [m*3;m*4;m*6]. split.
    + change (Near 1 [m*3;m*4;m*3] [m*3;m*4;m*6]). apply prefix_near,prefix_near,short_near;cbn;lia.
    + assert (p:Near 2 [m*4;m*6;m*6;m*4] [m*4;m*6;m*3]).
      { apply prefix_near,prefix_near,short_near;cbn;lia. }
      apply (reorder_law _ _ _ _ _ p);[apply Permutation_refl|].
      eapply Permutation_trans;[apply perm_skip;apply perm_swap|apply perm_swap].
Qed.

Lemma moved m a r t (h:Turn a 3 r t) (c:a=2 \/ a=4) : Between (Second m r) (Second m t).
Proof.
  destruct (proj1 (replacement_law a r t ltac:(change (a<>3);lia)) h) as [w [l g]].
  destruct (part_between m a c) as [u [x y]].
  assert (e:sameBag (Second m r) (Strip true m 3++Second m w))by exact (sheet_perm true m _ _ l).
  assert (f:sameBag (Second m t) (Strip true m a++Second m w))by exact (sheet_perm true m _ _ g).
  exists (u++Second m w). split.
  - exact (reorder_law _ _ _ _ _ (append_law _ _ _ _ x) (Permutation_sym e) (Permutation_refl _)).
  - exact (reorder_law _ _ _ _ _ (append_law _ _ _ _ y) (Permutation_sym f) (Permutation_refl _)).
Qed.

Theorem touch_law : TouchLaw.
Proof.
  intros m r t [h|h];[exact (moved m 2 _ _ h (or_introl eq_refl))|exact (moved m 4 _ _ h (or_intror eq_refl))].
Qed.

Theorem road_law : RoadLaw.
Proof.
  intros r s i j u v w t h d [a [b [e [f g]]]].
  assert (ok:Locked r s i j a b).
  { split;[exact (proj1 h)|]. split;[exact (proj1 d)|]. split;[exact e|]. split.
    - exact (reorder_law _ _ _ _ _ f (proj1 (proj2 h)) (proj1 (proj2 d))).
    - exact (reorder_law _ _ _ _ _ g (proj2 (proj2 h)) (proj2 (proj2 d))). }
  pose proof (proj1 (unchanged_law _ _ _ _ _ _ ok))as p.
  pose proof (proj2 (width_law _ _ (proj1 h)))as k. pose proof (proj2 (width_law _ _ (proj1 d)))as l.
  assert (z:Near b (Second (timesAll r) s) (Second (timesAll i) j))by exact (proj2 (proj2 (proj2 (proj2 ok)))).
  assert (eq:timesAll r=timesAll i) by exact (scale_fixed_law _ _ _ _ _ _ ok).
  rewrite <- eq in l,z. change (a+b<=3) in e. split;[exact p|].
  apply (reduce_law (timesAll r) s j). split;[exact k|]. split;[exact l|].
  split;[exact (eq_trans (odd_keep _ _ (proj1 h)) (eq_sym (odd_keep _ _ (proj1 d))))|].
  exact (higher_law b 3 _ _ ltac:(unfold leN;lia) z).
Qed.

Lemma corridor r s i j u v w t (h:Explains r s u v) (d:Explains i j w t)
    (p:sameBag r i) (x:StepTo s j) : exists a b, Trip 1 u v a b /\ Trip 2 w t a b.
Proof.
  pose proof (same_product _ _ p)as eq.
  assert (f:sameBag u w).
  { eapply Permutation_trans;[exact (proj1 (proj2 h))|].
    eapply Permutation_trans;[|exact (Permutation_sym (proj1 (proj2 d)))]. rewrite eq. now apply sheet_perm. }
  destruct (touch_law (timesAll r) s j x)as [b [l g]]. rewrite eq in g.
  exists u,b. split.
  - exists 0,1. split;[apply Nat.le_refl|]. split;[apply same_law;reflexivity|].
    exact (reorder_law _ _ _ _ _ l (Permutation_sym (proj2 (proj2 h))) (Permutation_refl _)).
  - exists 0,2. split;[apply Nat.le_refl|]. split;[apply same_law;exact (Permutation_sym f)|].
    exact (reorder_law _ _ _ _ _ g (Permutation_sym (proj2 (proj2 d))) (Permutation_refl _)).
Qed.

Lemma escape r s i j u v w t (h:Explains r s u v) (d:Explains i j w t)
    (p:sameBag r i) (x:StepTo s j) : PairRoute u v w t.
Proof.
  destruct (corridor _ _ _ _ _ _ _ _ h d p x) as [a [b [l g]]].
  split;[exact (round_law _ _ _ _ _ _ _ _ l (back_law _ _ _ _ _ g))|]. intros [f k].
  assert (other:Explains i j u v).
  { split;[exact (proj1 d)|]. split;[exact (Permutation_trans f (proj1 (proj2 d)))|
      exact (Permutation_trans k (proj2 (proj2 d)))]. }
  exact (unequal_law s j x (proj2 (only_law _ _ _ _ _ _ h other))).
Qed.

Theorem edge_law : EdgeLaw.
Proof.
  intros r s i j u v w t h d. split.
  - intros [g e]. destruct (road_law _ _ _ _ _ _ _ _ h d g)as [p k]. split;[exact p|].
    destruct k as [x|[x|x]];[|left;exact x|right;exact x].
    pose proof (transport_law _ _ _ _ _ _ h p x) as y. exfalso. apply e.
    split;[exact (Permutation_trans (proj1 (proj2 y)) (Permutation_sym (proj1 (proj2 d))))|
           exact (Permutation_trans (proj2 (proj2 y)) (Permutation_sym (proj2 (proj2 d))))].
  - intros [p [x|x]].
    + exact (escape _ _ _ _ _ _ _ _ h d p x).
    + destruct (escape _ _ _ _ _ _ _ _ d h (Permutation_sym p) x)as [l e].
      split;[exact (back_law _ _ _ _ _ l)|]. intros [f k]. apply e. split;now apply Permutation_sym.
Qed.
