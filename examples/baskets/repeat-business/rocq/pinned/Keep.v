From Stdlib Require Import Arith List Bool Lia.
Require Import RunNames Retired CompleteTable.

Definition sameView (n : nat) (x y : Seen) := Nat.eqb (gap n x y + gap n y x) 0.
Definition different (n : nat) (x y : Seen) := sameView n x y=false.
Definition edited (n : nat) (a : Rule) (x : Seen) (v : nat) : Rule :=
  fun y => if sameView n x y then v else a y.
Definition touched (n : nat) (l : Ledger) (x : Seen) :=
  existsb (fun row => sameView n x (fst row)) l.
Definition double (x : nat) := x+x.
Definition either (p q : Prop) := p \/ q.
Definition someN (p : nat -> Prop) := exists n, p n.

Definition Allowed : nat -> Rule -> Prop :=
fun n a => someRule (fun b => Ready n a b)
.

Definition Height : nat -> Rule -> Seen -> nat :=
fun n a x => addN (subN n (count n x)) (double (a x))
.

Definition CanChange : nat -> Rule -> Seen -> Prop :=
fun n a x => someRule (fun g =>
  both (Allowed n g) (both (neN (g x) (a x))
    (allSeen (fun y => implies (different n x y) (eqN (g y) (a y))))))
.

Definition OneStep : nat -> Rule -> Seen -> Prop :=
fun n a x => someN (fun v =>
  both (either (eqN (successor v) (a x)) (eqN (successor (a x)) v))
    (Allowed n (edited n a x v)))
.

Definition KeepAll : nat -> Ledger -> Rule -> Prop :=
fun n l a => allSeen (fun x => implies (CanChange n a x) (eqB (touched n l x) lit))
.

Definition Recognize : nat -> Ledger -> Rule -> Prop :=
fun n l a => allRule (fun g => implies (Completion n l g)
  (allSeen (fun x => eqN (a x) (g x))))
.

Definition HeightLaw : Prop :=
allN (fun n => allRule (fun a => implies (Allowed n a)
  (allSeen (fun x => allSeen (fun y => implies (different n x y)
    (implies (eqN (a y) (addN (a x) (gap n y x))) (ltN (Height n a x) (Height n a y))))))))
.

Definition UnitLaw : Prop :=
allN (fun n => allRule (fun a => implies (Allowed n a)
  (allSeen (fun x => iffP (CanChange n a x) (OneStep n a x)))))
.

Definition KeyLaw : Prop :=
allN (fun n => allRule (fun a => allRule (fun g => implies (Allowed n a)
  (implies (Allowed n g) (implies
    (allSeen (fun x => implies (OneStep n a x) (eqN (a x) (g x))))
    (allSeen (fun y => eqN (a y) (g y))))))))
.

Definition ExactLaw : Prop :=
allN (fun n => allLedger (fun l => allRule (fun a =>
  implies (Completion n l a) (iffP (Recognize n l a) (KeepAll n l a)))))
.

Definition BlankLaw : Prop :=
allN (fun n => allRule (fun a => implies (Allowed n a) (deny (CanChange n a empty))))
.

Definition FlexibleLaw : Prop :=
both (CanChange two (Reserve two one) (singleton zero))
     (CanChange two (Reserve two one) firstTwo)
.

Lemma self_view n x : sameView n x x=true.
Proof.
  unfold sameView. rewrite (proj1 (sub_gap n x x (self n x))). reflexivity.
Qed.

Lemma zeros n x y (h : sameView n x y=true) : gap n x y=0 /\ gap n y x=0.
Proof.
  unfold sameView in h. apply Nat.eqb_eq in h. lia.
Qed.

Lemma stable n a (h : Allowed n a) x y (p : sameView n x y=true) : a x=a y.
Proof.
  pose proof (proj2 (proj1 (rule_law _ _) h)) as d.
  pose proof (d x y) as u. pose proof (d y x) as v.
  destruct (zeros _ _ _ p) as [k l].
  unfold leN,addN in u,v. lia.
Qed.

Lemma count_le n x : count n x<=n.
Proof.
  induction n as [|n ih];[reflexivity|]. cbn [count]. destruct (x n);lia.
Qed.

Lemma income n a (h : Allowed n a) x : a x<=count n x.
Proof. exact (cap n a h x). Qed.

Lemma distance n x y : count n x+gap n y x=count n y+gap n x y.
Proof.
  unfold gap. induction n as [|n ih];[reflexivity|].
  cbn [count]. destruct (x n),(y n);cbn [andb negb];lia.
Qed.

Theorem height_law : HeightLaw.
Proof.
  intros n a _ x y p e. pose proof (distance n x y).
  pose proof (count_le n x). pose proof (count_le n y).
  unfold different,sameView in p. apply Nat.eqb_neq in p.
  unfold ltN,Height,addN,subN,double. unfold eqN,addN in e. lia.
Qed.

Lemma edit n a x v (h : Allowed n a) (root : different n x empty)
    (ok : forall y,different n x y -> v<=a y+gap n x y /\ a y<=v+gap n y x) :
    Allowed n (edited n a x v).
Proof.
  destruct (proj1 (rule_law _ _) h) as [base d].
  apply (proj2 (rule_law _ _)). split.
  - unfold edited. rewrite root. exact base.
  - intros y z. unfold leN,addN,edited.
    destruct (sameView n x y) eqn:b,(sameView n x z) eqn:c.
    + lia.
    + pose proof (proj1 (ok z c)).
      pose proof (triangle_law n x y z) as k. unfold leN,addN in k.
      pose proof (zeros _ _ _ b). lia.
    + pose proof (proj2 (ok y b)).
      pose proof (triangle_law n y z x) as k. unfold leN,addN in k.
      pose proof (zeros _ _ _ c). lia.
    + apply d.
Qed.

Lemma root_diff n a g x (h : Allowed n a) (u : Allowed n g) (diff : a x<>g x) :
    different n x empty.
Proof.
  unfold different. destruct (sameView n x empty) eqn:p;[|reflexivity].
  elim diff. rewrite (stable _ _ h _ _ p),(stable _ _ u _ _ p),
    (proj1 (proj1 (rule_law _ _) h)),(proj1 (proj1 (rule_law _ _) u)). reflexivity.
Qed.

Theorem unit_law : UnitLaw.
Proof.
  intros n a h x. split.
  - intros [g [good [ne same]]].
    assert (root : different n x empty).
    { apply (root_diff n a g x h good). unfold neN in ne. congruence. }
    assert (side : forall y, different n x y ->
        a x<=a y+gap n x y /\ a y<=a x+gap n y x /\
        g x<=a y+gap n x y /\ a y<=g x+gap n y x).
    { intros y z.
      pose proof (proj2 (proj1 (rule_law _ _) h)) as d.
      pose proof (proj2 (proj1 (rule_law _ _) good)) as u.
      split; [apply d|]. split;[apply d|]. rewrite <- (same _ z). split;apply u. }
    unfold neN in ne. destruct (Nat.lt_ge_cases (g x) (a x)) as [r|r].
    + exists (a x-1). split;[left;unfold eqN,successor;lia|].
      apply edit;try assumption. intros y z. specialize (side y z). lia.
    + exists (S (a x)). split;[right;reflexivity|].
      apply edit;try assumption. intros y z. specialize (side y z). lia.
  - intros [v [e r]]. exists (edited n a x v). split; [exact r|]. split.
    + unfold edited,neN. rewrite self_view. unfold either,eqN,successor in e. lia.
    + intros y diff. unfold edited. rewrite diff. reflexivity.
Qed.

Lemma rev_view n x y (p : different n x y) : different n y x.
Proof. unfold different,sameView in *. now rewrite Nat.add_comm. Qed.

Lemma height_bound n a (h : Allowed n a) x : Height n a x<=n+n.
Proof.
  pose proof (income _ _ h x). pose proof (count_le n x).
  unfold Height,addN,subN,double. lia.
Qed.

Theorem key_law : KeyLaw.
Proof.
  intros n a g h u fixed.
  assert (d : forall x y, a x<=a y+gap n x y) by exact (proj2 (proj1 (rule_law _ _) h)).
  assert (t : forall x y, g x<=g y+gap n x y) by exact (proj2 (proj1 (rule_law _ _) u)).
  assert (first : forall m x, n+n<Height n a x+m -> a x<=g x).
  { induction m as [|m ih];intros x bound.
    - pose proof (height_bound _ _ h x). lia.
    - destruct (Nat.le_gt_cases (a x) (g x)) as [le|gt]; [exact le|].
      assert (step : OneStep n a x).
      { exists (a x-1). split;[left;unfold eqN,successor;lia|].
        apply (edit _ _ _ _ h (root_diff n a g x h u ltac:(lia))).
        intros y sep. split.
        - specialize (d x y). lia.
        - specialize (d y x).
          destruct (Nat.eq_dec (a y) (a x+gap n y x)) as [eq|ne];[|lia].
          pose proof (height_law _ _ h _ _ sep eq) as v. unfold ltN in v.
          specialize (ih y ltac:(lia)). specialize (t y x). lia. }
      pose proof (fixed x step) as f. unfold eqN in f. lia. }
  assert (second : forall m x, Height n a x<m -> g x<=a x).
  { induction m as [|m ih];intros x bound;[lia|].
    destruct (Nat.le_gt_cases (g x) (a x)) as [le|gt];[exact le|].
    assert (step : OneStep n a x).
    { exists (S (a x)). split;[right;reflexivity|].
      apply (edit _ _ _ _ h (root_diff n a g x h u ltac:(lia))).
      intros y sep. split.
      - specialize (d x y).
        destruct (Nat.eq_dec (a x) (a y+gap n x y)) as [eq|ne];[|lia].
        pose proof (height_law _ _ h _ _ (rev_view _ _ _ sep) eq) as v.
        unfold ltN in v. specialize (ih y ltac:(lia)). specialize (t x y). lia.
      - specialize (d y x). lia. }
    pose proof (fixed x step) as f. unfold eqN in f. lia. }
  intro x. apply Nat.le_antisymm.
  - apply (first (S (n+n)) x). lia.
  - apply (second (S (n+n)) x). pose proof (height_bound _ _ h x). lia.
Qed.

Lemma hit n l x : touched n l x=true <-> exists y v, has l y v /\ sameView n x y=true.
Proof.
  unfold touched. rewrite existsb_exists. split.
  - intros [[y v] [e t]]. exists y,v. auto.
  - intros [y [v [e t]]]. exists (y,v). auto.
Qed.

Theorem exact_law : ExactLaw.
Proof.
  intros n l a c. split.
  - intros unique x [g [u [changed same]]].
    destruct (touched n l x) eqn:h;[reflexivity|].
    assert (f : FitsTable l g).
    { intros y v e.
      assert (t : different n x y).
      { unfold different. destruct (sameView n x y) eqn:eq;[|reflexivity].
        assert (touched n l x=true).
        { apply hit. exists y,v. auto. }
        congruence. }
      exact (eq_trans (same _ t) (proj1 c _ _ e)). }
    elim (changed (eq_sym (unique g (conj f u) x))).
  - intros keeps g d. apply (key_law n a g (proj2 c) (proj2 d)).
    intros x t.
    destruct (proj1 (hit _ _ _) (keeps x (proj2 (unit_law _ _ (proj2 c) x) t)))
      as [y [v [e w]]].
    exact (eq_trans (stable _ _ (proj2 c) _ _ w) (eq_trans (proj1 c y v e)
      (eq_trans (eq_sym (proj1 d y v e)) (eq_sym (stable _ _ (proj2 d) _ _ w))))).
Qed.

Theorem blank_law : BlankLaw.
Proof.
  intros n a h [g [t [e _]]].
  exact (e (eq_trans (proj1 (proj1 (rule_law _ _ ) t)) (eq_sym (proj1 (proj1 (rule_law _ _) h))))).
Qed.

Theorem flexible_law : FlexibleLaw.
Proof.
  split.
  - exists (Named two (singleton one)). split.
    + exists (Other two (Named two (singleton one))). apply named_law.
    + split;[discriminate|]. intros x t.
      unfold different,sameView,gap,two,zero,one,singleton in t.
      unfold eqN,Named,Reserve,two,one,Meet,singleton,andB,least.
      cbn [count] in t |- *. destruct (x 0),(x 1);first [reflexivity|discriminate].
  - exists (Named two firstTwo). split.
    + exists (Other two (Named two firstTwo)). apply named_law.
    + split; [discriminate|]. intros x t.
      unfold different,sameView,gap,two,firstTwo in t.
      unfold eqN,Named,Reserve,two,one,Meet,firstTwo,andB,least.
      cbn [count] in t |- *. destruct (x 0),(x 1);first [reflexivity|discriminate].
Qed.
