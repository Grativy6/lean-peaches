From Stdlib Require Import Arith Bool Lia.
Require Import RunNames.

Definition Rule := bool -> nat -> nat.
Definition someRule (p : Rule -> Prop) := exists f, p f.
Definition someBit (p : bool -> Prop) := exists b, p b.
Definition less (i j : nat) := Nat.ltb i j.
Definition eight := 8.
Definition sixteen := 16.
Definition skip (k i : nat) := if Nat.ltb i k then i else S i.

Definition Many : nat -> nat -> (nat -> Prop) -> Prop :=
fun n k p => someMap (fun f => both (both (Fits k n f) (Separate k f))
  (allN (fun i => implies (ltN i k) (p (f i)))))
.

Definition Legal : nat -> (nat -> nat) -> Prop :=
fun n f => allN (fun x => implies (ltN x n) (both (ltN (f x) n) (neN (f x) x)))
.

Definition Visible : nat -> nat -> (nat -> nat) -> Prop :=
fun n k f => both (Legal n f) (allN (fun x => implies (ltN x n)
  (Many n k (fun y => eqN (f y) (f x)))))
.

Definition Fixed : nat -> nat -> Prop :=
fun n k => someMap (fun f => Visible n k f)
.

Definition Hidden : nat -> nat -> Rule -> Prop :=
fun n k f => both (allB (fun b => Legal n (f b)))
  (allB (fun b => allN (fun x => implies (ltN x n)
    (Many n k (fun y => someBit (fun c => eqN (f c y) (f b x)))))))
.

Definition Unseen : nat -> nat -> Prop :=
fun n k => someRule (fun f => Hidden n k f)
.

Definition Partition : nat -> nat -> nat :=
fun k x => choose (less x k) k zero
.

Definition Picker : Rule :=
fun b x => choose b (choose (sameN x one) zero one)
                      (choose (sameN x zero) one zero)
.

Definition SplitLaw : Prop :=
allN (fun n => allN (fun k => implies (ltN zero n)
  (iffP (Fixed n (successor k)) (leN (addN (successor k) (successor k)) n))))
.

Definition SkipLaw : Prop :=
allN (fun n => allN (fun x => implies (ltN x (successor n))
  (Many (successor n) n (fun y => neN y x))))
.

Definition PickerLaw : Prop :=
allN (fun n => Hidden (successor (successor n)) (successor n) Picker)
.

Definition HiddenLaw : Prop :=
allN (fun n => allN (fun k => implies (ltN zero n)
  (iffP (Unseen n (successor k)) (ltN (successor k) n))))
.

Definition VisibleLaw : Prop :=
allN (fun n => allB (fun b => allN (fun x =>
  implies (eqN (Picker b x) (Picker b (choose b one zero)))
    (implies (ltN x (successor (successor n))) (eqN x (choose b one zero))))))
.

Definition FirstLaw : Prop :=
both (Fixed three one) (both (deny (Fixed three two)) (Unseen three two))
.

Definition DeskLaw : Prop :=
both (Fixed seventeen eight)
  (both (deny (Fixed seventeen (successor eight))) (Unseen seventeen sixteen))
.

Definition EmptyLaw : Prop :=
allN (fun k => both (Fixed zero k) (Unseen zero k))
.

Lemma two_buckets n k f (ok : Visible n k f) (positive : 0<n) : k+k<=n.
Proof.
  pose proof (proj1 ok 0 positive) as move.
  pose proof (proj2 (proj1 ok (f 0) (proj1 move))) as ne.
  destruct (proj2 ok 0 positive) as [g [[gs gi] ge]].
  destruct (proj2 ok _ (proj1 move)) as [h [[hs hi] he]].
  assert (diff : forall i j, i<k -> j<k -> g i<>h j).
  { intros i j a b eq. apply ne. exact (eq_trans (eq_sym (he j b)) (eq_trans (f_equal f (eq_sym eq)) (ge i a))). }
  set (put:=fun i => if Nat.ltb i k then g i else h (i-k)).
  apply (proj1 (capacity_law _ _)). exists put. split.
  - intros i bi. unfold put. destruct (Nat.ltb i k) eqn:e.
    + apply gs. now apply Nat.ltb_lt.
    + apply hs. apply Nat.ltb_ge in e. unfold ltN in *. lia.
  - apply (proj2 (label_law _ _)). intros i j a b e.
    unfold put,eqN in e. unfold ltN,eqN in *.
    destruct (Nat.ltb i k) eqn:x,(Nat.ltb j k) eqn:y;
      (apply Nat.ltb_lt in x || apply Nat.ltb_ge in x);
      (apply Nat.ltb_lt in y || apply Nat.ltb_ge in y).
    + exact (gi i j x y e).
    + elim (diff i (j-k) x ltac:(lia) e).
    + elim (diff j (i-k) y ltac:(lia) (eq_sym e)).
    + pose proof (hi (i-k) (j-k) ltac:(unfold ltN;lia) ltac:(unfold ltN;lia) e) as u.
      unfold eqN in u. lia.
Qed.

Lemma two_marks n k (pos : 0<k) (space : k+k<=n) : Visible n k (Partition k).
Proof.
  unfold Visible,Legal,both,allN,implies,ltN,neN,Partition,choose,less,zero.
  split.
  - intros x _. destruct (Nat.ltb x k) eqn:e.
    + apply Nat.ltb_lt in e. lia.
    + apply Nat.ltb_ge in e. lia.
  - intros x _. destruct (Nat.ltb x k) eqn:e.
    + exists (fun i => i). split.
      * split; [intros i hi;unfold ltN in *;lia|intros i j _ _ eq;exact eq].
      * intros i hi. rewrite (proj2 (Nat.ltb_lt _ _) hi). reflexivity.
    + exists (fun i => i+k). split.
      * split; [intros i hi;unfold ltN in *;lia|intros i j _ _ eq;unfold eqN in *;lia].
      * intros i _. rewrite (proj2 (Nat.ltb_ge (i+k) k) ltac:(lia)). reflexivity.
Qed.

Theorem split_law : SplitLaw.
Proof.
  intros n k pos. split.
  - intros [f h]. exact (two_buckets _ _ _ h pos).
  - intro hi. exists (Partition (S k)). exact (two_marks n (S k) ltac:(lia) hi).
Qed.

Lemma skip_fits n k x (hx : x<n) (sp : k<n) : Many n k (fun i=>i<>x).
Proof.
  exists (skip x). split;[split|].
  - intros i hi. unfold ltN,skip in *. destruct (Nat.ltb i x);lia.
  - intros i j _ _ e. unfold eqN,skip in *.
    destruct (Nat.ltb i x) eqn:p,(Nat.ltb j x) eqn:q;
      (apply Nat.ltb_lt in p || apply Nat.ltb_ge in p);
      (apply Nat.ltb_lt in q || apply Nat.ltb_ge in q);lia.
  - intros i _. unfold skip. destruct (Nat.ltb i x) eqn:p.
    + apply Nat.ltb_lt in p;lia.
    + apply Nat.ltb_ge in p;lia.
Qed.

Theorem skip_law : SkipLaw.
Proof.
  intros n x hx. exact (skip_fits _ _ _ hx (Nat.lt_succ_diag_r _)).
Qed.

Lemma picker_at_least n k (twoRows : 2<=n) (room : k<n) : Hidden n k Picker.
Proof.
  assert (pair : forall b x,(Picker b x=0 \/ Picker b x=1) /\ Picker b x<>x).
  { intros b x. unfold Picker,sameN,choose,zero,one.
    destruct (Nat.eqb x 0) eqn:a,(Nat.eqb x 1) eqn:g;
      (apply Nat.eqb_eq in a || apply Nat.eqb_neq in a);
      (apply Nat.eqb_eq in g || apply Nat.eqb_neq in g);destruct b;lia. }
  assert (good : forall b x, Picker b x<n).
  { intros b x. pose proof (proj1 (pair b x)). lia. }
  split.
  - intros b x _. exact (conj (good b x) (proj2 (pair b x))).
  - intros b x _. destruct (skip_fits n k _ (good b x) room) as [g [r c]].
    exists g. split;[assumption|]. intros i hi. pose proof (c i hi) as ne.
    destruct (proj1 (pair b x)) as [w|w];rewrite w in ne |- *.
    + exists false. unfold eqN,Picker,choose,sameN,one,zero.
      now rewrite (proj2 (Nat.eqb_neq _ _) ne).
    + exists true. unfold eqN,Picker,choose,sameN,one,zero.
      now rewrite (proj2 (Nat.eqb_neq _ _) ne).
Qed.

Theorem picker_law : PickerLaw.
Proof.
  intro n. apply picker_at_least;unfold successor;lia.
Qed.

Lemma miss_one n k x (hx : x<n) (h : Many n k (fun y=>y<>x)) : k<n.
Proof.
  destruct h as [g [[gs gi] ge]].
  set (tag:=fun i => if Nat.ltb i k then g i else x).
  apply (proj1 (capacity_law (S k) n)). exists tag. split.
  - intros i _. unfold tag. destruct (Nat.ltb i k) eqn:p.
    + apply gs. now apply Nat.ltb_lt.
    + exact hx.
  - apply (proj2 (label_law _ _)). intros i j a b e.
    unfold tag,eqN in e. unfold eqN. unfold ltN in a,b.
    destruct (Nat.ltb i k) eqn:l,(Nat.ltb j k) eqn:r;
      (apply Nat.ltb_lt in l || apply Nat.ltb_ge in l);
      (apply Nat.ltb_lt in r || apply Nat.ltb_ge in r).
    + exact (gi _ _ l r e).
    + elim (ge _ l e).
    + elim (ge _ r (eq_sym e)).
    + lia.
Qed.

Theorem hidden_law : HiddenLaw.
Proof.
  intros n k pos. split.
  - intros [f [legal privacy]].
    destruct (privacy off 0 pos) as [g [r c]].
    apply (miss_one n (successor k) (f off 0) (proj1 (legal off 0 pos))).
    exists g. split;[exact r|]. intros i hi e.
    destruct (c i hi) as [b w].
    exact (proj2 (legal b _ (proj1 r i hi)) (eq_trans w (eq_sym e))).
  - intro high. exists Picker. apply picker_at_least; unfold ltN,successor in *;lia.
Qed.

Theorem visible_law : VisibleLaw.
Proof.
  intros n b x e _. unfold eqN,Picker,sameN,choose,zero,one in *.
  destruct b;cbn in e |- *.
  - destruct (x =? 1) eqn:t;[apply Nat.eqb_eq in t;assumption|discriminate].
  - destruct (x =? 0) eqn:t;[apply Nat.eqb_eq in t;assumption|discriminate].
Qed.

Theorem first_law : FirstLaw.
Proof.
  split.
  - apply (proj2 (split_law 3 0 (Nat.lt_0_succ _))). change (2<=3). lia.
  - split.
    + intro h. pose proof (proj1 (split_law 3 1 (Nat.lt_0_succ _)) h) as bad.
      change (4<=3) in bad. lia.
    + exists Picker. exact (picker_law 1).
Qed.

Theorem desk_law : DeskLaw.
Proof.
  split.
  - apply (proj2 (split_law 17 7 (Nat.lt_0_succ _))). change (16<=17). lia.
  - split.
    + intro h. pose proof (proj1 (split_law 17 8 (Nat.lt_0_succ _)) h) as bad.
      change (18<=17) in bad. lia.
    + exists Picker. exact (picker_law 15).
Qed.

Theorem empty_law : EmptyLaw.
Proof.
  intro k. split.
  - exists (fun _ => 0). split; intros i h;unfold zero,ltN in h;lia.
  - exists Picker. split; intros b i h;unfold zero,ltN in h;lia.
Qed.
