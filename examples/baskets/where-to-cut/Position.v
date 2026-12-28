From Stdlib Require Import Arith Bool List Lia.
Require Import RunNames Interval.
Import ListNotations.

Definition minusC (i j:nat) := i-j.
Definition ifBoth (a i j m yes no:nat) := if (a<=?i) && (j<=?m) then yes else no.
Definition knows {T : Type} (P Q : list T -> Prop) (m:nat) (tag:nat->nat) :=
  exists read : list T -> nat -> Prop, forall xs : list T, length xs=m -> forall i, i<=m ->
    (read xs (tag i) <-> success P Q xs i).
Definition possible {T : Type} (P Q : list T -> Prop) (m slots : nat) :=
  exists tag, Fits (m+1) slots tag /\ knows P Q m tag.

Definition Spaces : nat -> nat -> nat -> nat :=
fun m a b => plusC one (minusC (plusC m one) (plusC a b))
.

Definition MustSplit : nat -> nat -> nat -> (nat -> nat) -> Prop :=
fun m a b tag => allN (fun i => allN (fun j =>
  implies (Band m a b i) (implies (leN j m)
    (implies (eqN (tag i) (tag j)) (eqN i j)))))
.

Definition Cell : nat -> nat -> nat -> nat -> nat :=
fun m a b i => ifBoth a i (plusC i b) m (plusC one (minusC i a)) zero
.

Definition IndexAt : nat -> nat -> nat :=
fun a i => choose (sameN i zero) zero (minusC (plusC a i) one)
.

Definition TagLaw : Prop :=
allProblems (fun _ P Q a b => allN (fun m => allMap (fun tag =>
  iffP (knows P Q m tag) (MustSplit m a b tag))))
.

Definition RankLaw : Prop :=
allProblems (fun _ P Q a b => allN (fun m => both
  (Fits (plusC m one) (Spaces m a b) (Cell m a b))
  (knows P Q m (Cell m a b))))
.

Definition StampLaw : Prop :=
allProblems (fun _ P Q a b => allN (fun m => allN (fun slots =>
  iffP (possible P Q m slots) (leN (Spaces m a b) slots))))
.

Definition WidthLaw : Prop :=
allProblems (fun _ P Q a b => allN (fun m => allN (fun bits =>
  iffP (possible P Q m (power bits)) (leN (Spaces m a b) (power bits)))))
.

Definition UniversalLaw : Prop :=
allProblems (fun _ P Q a b => allN (fun m => allMap (fun tag =>
  iffP (knows P Q m tag) (allProblems (fun _ R S c d =>
    implies (both (eqN a c) (eqN b d)) (knows R S m tag))))))
.

Theorem tag_law : TagLaw.
Proof.
  intros T P Q a b p q m tag. split.
  - intros [fn read] i j [u v] top e. change (i+b<=m) in v.
    destruct (window p q m i i u (Nat.le_refl _) v) as [xs [len good]].
    pose proof (proj2 (read xs len i ltac:(lia))
       (proj2 (good i) (conj (Nat.le_refl _) (Nat.le_refl _))))as yes.
    change (tag i=tag j) in e. rewrite e in yes.
    exact (Nat.le_antisymm _ _ (proj1 (proj1 (good j) (proj1 (read xs len j top) yes)))
              (proj2 (proj1 (good j) (proj1 (read xs len j top) yes)))).
  - intro split. exists (fun xs stamp => exists k, tag k=stamp /\ success P Q xs k).
    intros xs len i le. split.
    + intros [k [eq ok]]. pose proof (space_law _ _ _ _ _ p q xs k ok)as h.
      unfold width in h. rewrite len in h.
      assert (e : k=i) by exact (split _ _ h le eq). now subst k.
    + intro good. exists i. auto.
Qed.

Theorem rank_law : RankLaw.
Proof.
  intros T P Q a b p q m. split.
  - intros i _. unfold ltN,Spaces,Cell,ifBoth,plusC,minusC,one,zero.
    destruct ((a<=?i) && (i+b<=?m))eqn:e.
    + apply andb_true_iff in e. destruct e as [l h]. apply Nat.leb_le in l. apply Nat.leb_le in h. lia.
    + lia.
  - apply (proj2 (tag_law _ _ _ _ _ p q m _)).
    intros i j [x y] _ e. change (a<=i)in x. change(i+b<=m)in y.
    unfold eqN,Cell,ifBoth,plusC,minusC,one,zero in e.
    assert (h : (a<=?i) && (i+b<=?m)=true) by (apply andb_true_iff;split;now apply Nat.leb_le).
    rewrite h in e. unfold eqN. destruct ((a<=?j) && (j+b<=?m))eqn:f.
    + apply andb_true_iff in f. destruct f as [l _]. apply Nat.leb_le in l. lia.
    + lia.
Qed.
Lemma seat m a b i (h : i<Spaces m a b) :
    IndexAt a i <= m /\
       ((i=0 /\ IndexAt a i=0) \/ (Band m a b (IndexAt a i) /\ IndexAt a i+1=a+i)).
Proof.
  unfold Spaces,plusC,minusC,one in h. destruct i as [|i].
  - split. apply Nat.le_0_l. left. split;reflexivity.
  - assert (e : IndexAt a (S i)=a+i).
    { unfold IndexAt,choose,sameN,zero,one,minusC,plusC. cbn [Nat.eqb]. lia. }
    rewrite e. split. lia. right. unfold Band,both,leN,plusC. lia.
Qed.

Theorem stamp_law : StampLaw.
Proof.
  intros T P Q a b p q m slots. split.
  - intros [tag [fit reads]]. pose proof (proj1 (tag_law _ _ _ _ _ p q _ _) reads)as apart.
    apply (proj1 (capacity_law _ _)).
    exists (fun i => tag (IndexAt a i)). split.
    + intros i h. apply fit. unfold ltN. pose proof (proj1 (seat m a b i h)). lia.
    + apply (proj2 (label_law _ _)). intros i j hi hj eq.
      destruct (seat m a b i hi) as [low x]. destruct (seat m a b j hj)as [high y].
      change (tag (IndexAt a i)=tag (IndexAt a j))in eq.
      pose proof (proj1 p)as pos.
      unfold eqN. destruct x as [[x1 x2]|[x1 x2]];destruct y as [[y1 y2]|[y1 y2]].
      * lia.
      * assert (e : IndexAt a j=IndexAt a i)by exact (apart _ _ y1 low (eq_sym eq)).
        assert (l : a<= IndexAt a j)by exact (proj1 y1). lia.
      * assert (e : IndexAt a i=IndexAt a j)by exact (apart _ _ x1 high eq).
        assert (l : a<= IndexAt a i)by exact (proj1 x1). lia.
      * assert (e : IndexAt a i=IndexAt a j)by exact (apart _ _ x1 high eq). lia.
  - intro le. destruct (rank_law _ _ _ _ _ p q m) as [fit read].
    exists (Cell m a b). split. intros i h. exact (Nat.lt_le_trans _ _ _ (fit i h) le).
    exact read.
Qed.
Theorem width_law : WidthLaw.
Proof. intros T P Q a b p q m n. exact (stamp_law T P Q a b p q m (power n)). Qed.
Theorem universal_law : UniversalLaw.
Proof.
  intros T P Q a b p q m tag. split.
  - intros h V R S c d u v [e f]. unfold eqN in e,f. subst c d.
    exact (proj2 (tag_law _ _ _ _ _ u v m tag) (proj1 (tag_law _ _ _ _ _ p q m tag) h)).
  - intro all. exact (all T P Q a b p q (conj eq_refl eq_refl)).
Qed.
