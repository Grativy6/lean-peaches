From Stdlib Require Import Arith Bool List Lia.
Require Import RunNames.
Import ListNotations.

Definition plusC (a b : nat) := a+b.
Definition width {T : Type} (xs : list T) := length xs.
Definition allLists (T : Type) (p : list T -> Prop) := forall xs, p xs.
Definition someList (T : Type) (p : list T -> Prop) := exists xs, p xs.

Definition Keeps {T : Type} (P : list T -> Prop) (z : T) :=
  forall xs ys, (forall x, In x xs -> x=z \/ In x ys) -> P xs -> P ys.
Definition Price {T : Type} (P : list T -> Prop) (a : nat) :=
  1<=a /\ (forall xs, P xs -> a <= length xs) /\
  (exists z, Keeps P z) /\ exists xs, length xs=a /\ P xs.
Definition allProblems
    (goal : forall T : Type, (list T -> Prop) -> (list T -> Prop) -> nat -> nat -> Prop) :=
  forall T P Q a b, Price P a -> Price Q b -> goal T P Q a b.
Definition success {T : Type} (P Q : list T -> Prop) (xs : list T) (k : nat) :=
  P (firstn k xs) /\ Q (skipn k xs).

Definition Band : nat -> nat -> nat -> nat -> Prop :=
fun m a b i => both (leN a i) (leN (plusC i b) m)
.

Definition Inside : nat -> nat -> nat -> Prop :=
fun lo hi k => both (leN lo k) (leN k hi)
.

Definition SpaceLaw : Prop :=
allProblems (fun T P Q a b => allLists T (fun xs => allN (fun k =>
  implies (success P Q xs k) (Band (width xs) a b k))))
.

Definition BetweenLaw : Prop :=
allProblems (fun T P Q _ _ => allLists T (fun xs =>
  allN (fun lo => allN (fun hi => allN (fun i =>
    implies (success P Q xs lo) (implies (success P Q xs hi)
      (implies (Inside lo hi i) (success P Q xs i))))))))
.

Definition BlankLaw : Prop :=
allProblems (fun T P Q _ _ => allN (fun m =>
  someList T (fun xs => both (eqN (width xs) m)
    (allN (fun k => deny (success P Q xs k))))))
.

Definition IntervalLaw : Prop :=
allProblems (fun T P Q a b => allN (fun m =>
  allN (fun lo => allN (fun hi => implies (leN lo hi)
    (iffP (both (leN a lo) (leN (plusC hi b) m))
      (someList T (fun xs => both (eqN (width xs) m)
        (allN (fun k => iffP (success P Q xs k) (Inside lo hi k))))))))))
.

Theorem space_law : SpaceLaw.
Proof.
  intros S A B lo hi p q xs i [h k].
  destruct p as [_ [l _]]. destruct q as [pos [r _]].
  specialize (l _ h). specialize (r _ k).
  rewrite length_firstn in l. rewrite length_skipn in r.
  change (lo<=i /\ i+hi<=length xs). lia.
Qed.

Section Lists.
Context {T : Type} {P Q : list T -> Prop} {a b : nat}.

Lemma mem_left (xs : list T) i u : In u (firstn i xs) -> In u xs.
Proof. intro m. rewrite <-(firstn_skipn i xs). apply in_or_app. left. exact m. Qed.
Lemma mem_right (xs : list T) i u : In u (skipn i xs) -> In u xs.
Proof. intro m. rewrite <-(firstn_skipn i xs). apply in_or_app. right. exact m. Qed.

Lemma front_grows (c : Price P a) xs i j (l : i<=j) (h : P (firstn i xs)) :
    P (firstn j xs).
Proof.
  destruct c as [_ [_ [[z ok] _]]].
  refine (ok _ _ _ h). intros x m. right. apply (mem_left _ i).
  now rewrite firstn_firstn, Nat.min_l by lia.
Qed.
Lemma back_grows (c : Price Q b) xs i j (l : i<=j) (h : Q (skipn j xs)) :
    Q (skipn i xs).
Proof.
  destruct c as [_ [_ [[z ok] _]]].
  refine (ok _ _ _ h). intros x m. right. apply (mem_right _ (j-i)).
  rewrite skipn_skipn. now replace (j-i+i)with j by lia.
Qed.

Lemma left_stop (price : Price P a) k (bound : a<=k) :
    exists x : list T, length x=k /\ P x /\ forall i, P (firstn i x) -> k<=i.
Proof.
  destruct price as [pos [floor [[z ok] [r [len good]]]]].
  pose (pad:=repeat z (k-a)).
  assert (lp : length pad=k-a) by apply repeat_length.
  exists (pad++r). split. rewrite length_app. lia. split.
  - refine (ok _ _ _ good). intros x h. right. apply in_or_app. now right.
  - intros i h. rewrite firstn_app in h.
    assert (n : a<=length (firstn (i-length pad) r)).
    { apply floor. refine (ok _ _ _ h). intros y e.
      destruct (in_app_or _ _ _ e) as [m|m].
      - left. exact (repeat_spec _ _ _ (mem_left _ _ _ m)).
      - now right. }
    rewrite length_firstn in n. lia.
Qed.
Lemma right_stop (price : Price Q b) k (bound : b<=k) :
    exists x : list T, length x=k /\ Q x /\ forall i, Q (skipn i x) -> i=0.
Proof.
  destruct price as [pos [floor [[z ok] [r [len good]]]]].
  pose (pad:=repeat z (k-b)).
  assert (lp : length pad=k-b) by apply repeat_length.
  exists (r++pad). split. rewrite length_app. lia. split.
  - refine (ok _ _ _ good). intros x h. right. apply in_or_app. now left.
  - intros i h. rewrite skipn_app in h.
    assert (n : b<=length (skipn i r)).
    { apply floor. refine (ok _ _ _ h). intros y e.
      destruct (in_app_or _ _ _ e) as [m|m].
      - now right.
      - left. exact (repeat_spec _ _ _ (mem_right _ _ _ m)). }
    rewrite length_skipn in n. lia.
Qed.

Lemma window (p : Price P a) (q : Price Q b) m i j
    (low : a<=i) (ord : i<=j) (top : j+b<=m) :
    exists xs : list T, length xs=m /\ forall k, success P Q xs k <-> i<=k /\ k<=j.
Proof.
  destruct (left_stop p i low)as [x [lx [px early]]].
  destruct (right_stop q (m-j) ltac:(lia))as [y [ly [qy late]]].
  destruct (proj1 (proj2 (proj2 p)))as [z _].
  pose (w:=repeat z (j-i)).
  assert (first : length(x++w)=j) by (unfold w;rewrite length_app,repeat_length;lia).
  pose (xs:=(x++w)++y).
  assert (front : firstn i xs=x).
  { unfold xs. rewrite <-app_assoc,<-lx,firstn_app,firstn_all,Nat.sub_diag,firstn_0.
    now rewrite app_nil_r. }
  assert (back : skipn j xs=y).
  { unfold xs. rewrite <-first,skipn_app,skipn_all,Nat.sub_diag. reflexivity. }
  exists xs. split. unfold xs. rewrite length_app,first. lia.
  intro k. split.
  - intros [hk dk]. split.
    + destruct (le_dec k i)as [u|u]. 2:lia.
      apply early. rewrite <-front,firstn_firstn,Nat.min_l by lia. exact hk.
    + destruct (le_dec j k)as [u|u]. 2:lia.
      assert (h : k-j=0).
      { apply late. rewrite <-back,skipn_skipn. now replace (k-j+j)with k by lia. }
      lia.
  - intros [u v]. split. apply (front_grows p xs i k u). now rewrite front.
    apply (back_grows q xs k j v). now rewrite back.
Qed.
End Lists.

Theorem between_law : BetweenLaw.
Proof.
  intros S A B r s p q xs lo hi i [x _] [_ y] [l h].
  exact (conj (front_grows p xs lo i l x) (back_grows q xs i hi h y)).
Qed.

Theorem blank_law : BlankLaw.
Proof.
  intros S A B r s p q m.
  destruct p as [pos [floor [[z ok] _]]].
  exists (repeat z m). split. apply repeat_length.
  intros i [h _].
  assert (x : r<=length (@nil S)).
  { apply floor. refine (ok _ _ _ h). intros u e.
    left. exact (repeat_spec _ _ _ (mem_left _ _ _ e)). }
  cbn in x. lia.
Qed.
Theorem interval_law : IntervalLaw.
Proof.
  intros S A B r s p q m i j le. split.
  - intros [u v]. exact (window p q m i j u le v).
  - intros [xs [len pass]].
    pose proof (space_law S A B r s p q xs i (proj2 (pass i) (conj (Nat.le_refl i) le)))as x.
    pose proof (space_law S A B r s p q xs j (proj2 (pass j) (conj le (Nat.le_refl j))))as y.
    unfold eqN in len. rewrite len in y. exact (conj (proj1 x) (proj2 y)).
Qed.
