From Stdlib Require Import Arith Lia Bool List Sorting.Permutation.
Import ListNotations.
Require Import RunNames LineItems BlindTables SecondPeak Overlap Ends PeelBack OddGap Postage TallyBook Labels WhereFrom Twice Shadow Levels OneScale CloseMail RidgeGap SmallCuts Matches Dispatch Stamp ColorsByHand.

Definition ChooseRule : Sender -> Sender -> bool -> Sender :=
fun f g c u v => orB (andB (notB c) (f u v)) (andB c (g u v))
.

Definition Loose : Sender -> Sender -> nat -> Row -> Row -> Row -> Row -> bool -> Prop :=
fun f g k u v p q z => either (Sends f k u v p q z) (Sends g k u v p q z)
.

Definition Tagged : Sender -> Sender -> nat -> Row -> Row -> Row -> Row -> bool -> bool -> Prop :=
fun f g k u v p q z c => either (Sends (ChooseRule f g c) k u v p q z)
  (someN (fun n => both (eqN k (successor n)) (Sends (ChooseRule f g (notB c)) n u v p q z)))
.

Definition Guard : Sender -> Sender -> Prop :=
fun f g => allRows (fun u => allRows (fun v => allRows (fun w => allRows (fun t => allRows (fun p => allRows (fun q => allB (fun z => implies (Possible u v) (implies (Possible w t)
   (implies (Loose f g one u v p q z) (implies (Loose f g two w t p q z) (ExactMail u v w t)))))))))))
.

Definition Protected : Sender -> Sender -> Prop :=
fun f g => allRows (fun u => allRows (fun v => allRows (fun w => allRows (fun t => allRows (fun p => allRows (fun q => allB (fun z => allB (fun c => implies (Possible u v) (implies (Possible w t)
   (implies (Tagged f g one u v p q z c) (implies (Tagged f g two w t p q z c) (ExactMail u v w t))))))))))))
.

Definition Together : Sender -> Sender -> Prop :=
fun f g => allRows (fun u => allRows (fun v => allRows (fun w => allRows (fun t => implies (Possible u v) (implies (Possible w t)
   (implies (PairRoute u v w t) (eqB (f u v) (g u v))))))))
.

Definition RespectLaw : Prop :=
allSenders (fun f => allSenders (fun g => implies (Guard f g) (both (Protects f) (Protects g))))
.

Definition SharedLaw : Prop :=
allSenders (fun f => allSenders (fun g => implies (Guard f g) (Together f g)))
.

Definition PoolLaw : Prop :=
allSenders (fun f => allSenders (fun g => iffP (Guard f g)
 (both (Protects f) (both (Protects g) (Together f g)))))
.

Definition NameLaw : Prop :=
allSenders (fun f => allSenders (fun g =>
  iffP (Protected f g) (both (Protects f) (Protects g))))
.

Definition WireLaw : Prop :=
Protected Slips Fives
.

Theorem respect_law : RespectLaw.
Proof.
  intros f g h. split;intros u v w t p q z a b x y;apply (h u v w t p q z a b);
    [left|left|right|right];assumption.
Qed.

Lemma agree_bit (x y a b:bool) (p:x<>a) (q:y<>a) (r:x<>b) :
    x=y /\ a=b.
Proof. destruct x,y,a,b;split;congruence. Qed.

Lemma both_ends f g r s i j u v w t (ok:Guard f g)
    (h:Explains r s u v) (d:Explains i j w t) (p:sameBag r i) (x:StepTo s j) :
    f u v=g u v /\ f w t=g w t.
Proof.
  destruct (corridor _ _ _ _ _ _ _ _ h d p x)as [a [b [l k]]].
  pose proof (proj2 (escape _ _ _ _ _ _ _ _ h d p x))as reject.
  assert (bad:forall z,Loose f g 1 u v a b z->Loose f g 2 w t a b z->False).
  { intros z y z'. apply reject. apply (ok _ _ _ _ a b z);[exists r,s|exists i,j| |];assumption. }
  apply agree_bit;intro e.
  - apply (bad (f u v));left;[split;[exact l|left;reflexivity]|split;[exact k|left;exact (eq_sym e)]].
  - apply (bad (g u v));[right;split;[exact l|left;reflexivity]|left;split;[exact k|left;exact (eq_sym e)]].
  - apply (bad (f u v));[left;split;[exact l|left;reflexivity]|right;split;[exact k|left;exact (eq_sym e)]].
Qed.

Theorem shared_law : SharedLaw.
Proof.
  intros f g ok u v w t [r [s h]] [i [j d]] e.
  destruct (proj1 (edge_law _ _ _ _ _ _ _ _ h d) e)as [p [x|y]].
  - exact (proj1 (both_ends _ _ _ _ _ _ _ _ _ _ ok h d p x)).
  - exact (proj2 (both_ends _ _ _ _ _ _ _ _ _ _ ok d h (Permutation_sym p) y)).
Qed.

Lemma loose_bound f g n u v a b z (h:Loose f g n u v a b z) : Trip n u v a b.
Proof. destruct h as [[l _]|[l _]];assumption. Qed.

Lemma tighten f g n u v a b z (same:f u v=g u v) (h:Loose f g n u v a b z) : Sends f n u v a b z.
Proof. destruct h as [l|k];[exact l|]. unfold Sends. rewrite same. exact k. Qed.

Theorem pool_law : PoolLaw.
Proof.
  intros f g. split.
  - intro h. destruct (respect_law _ _ h)as [x y]. split;[exact x|]. split;[exact y|exact (shared_law _ _ h)].
  - intros [a [_ e]] u v w t p q z h d x y.
    assert (dn:~ ~ExactMail u v w t).
    { intro ne.
      assert (walk:PairRoute u v w t).
      { split;[|exact ne]. exact (round_law _ _ _ _ _ _ _ _ (loose_bound _ _ _ _ _ _ _ _ x)
           (back_law _ _ _ _ _ (loose_bound _ _ _ _ _ _ _ _ y))). }
      assert (rev:PairRoute w t u v).
      { split;[exact (back_law _ _ _ _ _ (proj1 walk))|].
        intros [l r]. apply ne. split;apply Permutation_sym;assumption. }
      apply ne. apply (a _ _ _ _ p q z h d).
      - exact (tighten _ _ _ _ _ _ _ _ (e _ _ _ _ h d walk) x).
      - exact (tighten _ _ _ _ _ _ _ _ (e _ _ _ _ d h rev) y). }
    destruct (bagTest u w)eqn:l,(bagTest v t)eqn:r.
    + split;apply (proj1 (equality_law _ _));assumption.
    + exfalso. apply dn. intro bad. pose proof (proj2 (equality_law _ _) (proj2 bad)). unfold eqB,lit in *. congruence.
    + exfalso. apply dn. intro bad. pose proof (proj2 (equality_law _ _) (proj1 bad)). unfold eqB,lit in *. congruence.
    + exfalso. apply dn. intro bad. pose proof (proj2 (equality_law _ _) (proj1 bad)). unfold eqB,lit in *. congruence.
Qed.

Lemma tag_bound f g n u v a b z c (h:Tagged f g n u v a b z c) : Trip n u v a b.
Proof. destruct h as [[l _]|[j [e [q _]]]];[exact l|].
  apply (trip_law j n);[unfold eqN,successor,leN in *;lia|exact q]. Qed.

Lemma respective f g c k u v p q z :
    Sends (ChooseRule f g c) k u v p q z <-> Sends (if c then g else f) k u v p q z.
Proof. unfold Sends,ChooseRule,orB,andB,notB. destruct c,(g u v),(f u v);reflexivity. Qed.

Theorem name_law : NameLaw.
Proof.
  intros f g. split.
  - intro h. split;intros u v w t p q z a b x y.
    + apply (h u v w t p q z false a b);left;apply (proj2 (respective _ _ _ _ _ _ _ _ _));assumption.
    + apply (h u v w t p q z true a b);left;apply (proj2 (respective _ _ _ _ _ _ _ _ _));assumption.
  - intros [a b] u v w t p q z c h d x y.
    pose proof (tag_bound _ _ _ _ _ _ _ _ _ y)as total.
    destruct x as [l|[n [e [j _]]]].
    + destruct y as [k|[n [e [j _]]]].
      * assert (safe:Protects (if c then g else f)) by (destruct c;assumption).
        apply (safe u v w t p q z h d);
        [exact (proj1 (respective f g c _ _ _ _ _ _) l)|exact (proj1 (respective f g c _ _ _ _ _ _) k)].
      * change (2=S n)in e. replace n with 1 in j by lia.
        exact (distance_law _ _ _ _ h d (round_law _ _ _ _ _ _ _ _ (proj1 l) (back_law _ _ _ _ _ j))).
    + change (1=S n)in e. replace n with 0 in j by lia.
      exact (distance_law _ _ _ _ h d (round_law _ _ _ _ _ _ _ _ j (back_law _ _ _ _ _ total))).
Qed.

Theorem wire_law : WireLaw.
Proof. apply (proj2 (name_law Slips Fives)). split;[exact slip_law|exact five_law]. Qed.
