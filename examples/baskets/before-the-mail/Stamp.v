From Stdlib Require Import Arith Lia Bool List Sorting.Permutation.
Import ListNotations.
Require Import RunNames LineItems BlindTables SecondPeak Overlap Ends PeelBack OddGap Postage TallyBook Labels WhereFrom Twice Shadow Levels OneScale CloseMail RidgeGap SmallCuts Matches Dispatch.

Definition Sender := Row -> Row -> bool.
Definition allSenders (p:Sender -> Prop) := forall f,p f.
Definition Decision := Row -> Row -> bool -> bool.
Definition allDecisions (p:Decision -> Prop) := forall f,p f.

Definition Sends : Sender -> nat -> Row -> Row -> Row -> Row -> bool -> Prop :=
fun f k u v p q z => both (Trip k u v p q)
  (either (eqB (f u v) z) (someN (fun n => both (eqN k (successor n)) (Trip n u v p q))))
.

Definition Protects : Sender -> Prop :=
fun f => allRows (fun u => allRows (fun v => allRows (fun w => allRows (fun t => allRows (fun p => allRows (fun q => allB (fun z =>
  implies (Possible u v) (implies (Possible w t)
    (implies (Sends f one u v p q z) (implies (Sends f two w t p q z) (ExactMail u v w t)))))))))))
.

Definition Colors : Sender -> Prop :=
fun f => allRows (fun u => allRows (fun v => allRows (fun w => allRows (fun t => implies (Possible u v) (implies (Possible w t)
  (implies (PairRoute u v w t) (deny (eqB (f u v) (f w t)))))))))
.

Definition Slips : Sender :=
fun u v => oddN (addN (total u) (total v))
.

Definition Fives : Sender :=
fun u v => oddN (hits (OddList u v) three)
.

Definition Chains : Sender :=
fun u v => oddN (addN (total (EvenList u)) (total (OddList u v)))
.

Definition FitMove : Sender -> Prop :=
fun f => allRows (fun r => allRows (fun s => allRows (fun i1 => allRows (fun i2 => allRows (fun u => allRows (fun v => allRows (fun w => allRows (fun t => implies (Explains r s u v) (implies (Explains i1 i2 w t)
  (implies (sameBag r i1) (implies (StepTo s i2) (deny (eqB (f u v) (f w t))))))))))))))
.

Definition CriterionLaw : Prop :=
allSenders (fun f => iffP (Protects f) (Colors f))
.

Definition ChangeLaw : Prop :=
allSenders (fun f => iffP (Protects f) (FitMove f))
.

Definition SlipLaw : Prop :=
Protects Slips
.

Definition FiveLaw : Prop :=
Protects Fives
.

Definition ChainLaw : Prop :=
deny (Protects Chains)
.

Definition ConstantLaw : Prop :=
allB (fun c => deny (Protects (fun _ _ => c)))
.

Definition RefuteLaw : Prop :=
allSenders (fun f => allDecisions (fun g =>
  implies (allRows (fun p => allRows (fun q =>
    implies (Trip one blank SixTwos p q) (eqB (g p q (f p q)) lit))))
  (someRow (fun p => someRow (fun q =>
    both (Trip two blank NewPeak p q) (eqB (g p q (f p q)) lit))))))
.

Lemma required f (ok:Protects f) : FitMove f.
Proof.
  intros r s i j u v w t h d p x eq.
  destruct (corridor _ _ _ _ _ _ _ _ h d p x) as [a [b [l g]]].
  pose proof (proj2 (escape _ _ _ _ _ _ _ _ h d p x))as reject.
  apply reject. apply (ok u v w t a b (f u v)).
  - exists r,s. exact h.
  - exists i,j. exact d.
  - split;[exact l|left;reflexivity].
  - split;[exact g|left;symmetry;exact eq].
Qed.

Lemma forced f (g:FitMove f) : Colors f.
Proof.
  intros u v w t [r [s h]] [i [j d]] close eq.
  destruct (proj1 (edge_law _ _ _ _ _ _ _ _ h d) close)as [p [x|y]].
  - exact (g _ _ _ _ _ _ _ _ h d p x eq).
  - exact (g _ _ _ _ _ _ _ _ d h (Permutation_sym p) y (eq_sym eq)).
Qed.

Lemma enough f (g:Colors f) : Protects f.
Proof.
  intros u v w t p q z h d [x s] [y b].
  assert (step:Trip 3 u v w t)by exact (round_law _ _ _ _ _ _ _ _ x (back_law _ _ _ _ _ y)).
  destruct s as [i|[n [e l]]].
  - destruct b as [j|[n [e l]]].
    + assert (dn:~ ~ExactMail u v w t) by
        (intro ne;exact (g _ _ _ _ h d (conj step ne) (eq_trans i (eq_sym j)))).
      destruct (bagTest u w)eqn:a, (bagTest v t)eqn:b.
      * split;apply (proj1 (equality_law _ _));assumption.
      * exfalso. apply dn. intro bad. pose proof (proj2 (equality_law _ _) (proj2 bad)). unfold eqB,lit in *. congruence.
      * exfalso. apply dn. intro bad. pose proof (proj2 (equality_law _ _) (proj1 bad)). unfold eqB,lit in *. congruence.
      * exfalso. apply dn. intro bad. pose proof (proj2 (equality_law _ _) (proj1 bad)). unfold eqB,lit in *. congruence.
    + change (2=S n)in e. replace n with 1 in l by lia.
      exact (distance_law _ _ _ _ h d (round_law _ _ _ _ _ _ _ _ x (back_law _ _ _ _ _ l))).
  - change (1=S n)in e. replace n with 0 in l by lia.
    exact (distance_law _ _ _ _ h d (round_law _ _ _ _ _ _ _ _ l (back_law _ _ _ _ _ y))).
Qed.

Theorem criterion_law : CriterionLaw.
Proof. intro f. split;[intro p;exact (forced f (required f p))|exact (enough f)]. Qed.

Theorem change_law : ChangeLaw.
Proof. intro f. split;[exact (required f)|intro g;exact (enough f (forced f g))]. Qed.

Lemma opposite x y (e:x+1=y \/ y+1=x) : oddN x <> oddN y.
Proof.
  unfold oddN. intro h. pose proof (Nat.div_mod x 2 ltac:(lia)).
  pose proof (Nat.div_mod y 2 ltac:(lia)). pose proof (Nat.mod_upper_bound x 2 ltac:(lia)).
  pose proof (Nat.mod_upper_bound y 2 ltac:(lia)).
  destruct (x mod 2 =? 1)eqn:u,(y mod 2 =? 1)eqn:v;try discriminate;
    try apply Nat.eqb_eq in u;try apply Nat.eqb_eq in v;
    try apply Nat.eqb_neq in u;try apply Nat.eqb_neq in v;lia.
Qed.

Lemma next_length m r t (h:StepTo r t) :
    length (Second m r)+1=length (Second m t) \/ length (Second m t)+1=length (Second m r).
Proof.
  assert (cmp:forall a, Turn a 3 r t -> a+length (Second m r)=3+length (Second m t)).
  { intros a p.
    assert (g:sameBag (Strip true m a++Second m r) (Strip true m 3++Second m t))by
      exact (sheet_perm true m _ _ p).
    pose proof (Permutation_length g)as e. rewrite !length_app in e.
    assert (x:length (Strip true m a)=a)by exact (length_law true m a).
    assert (y:length (Strip true m 3)=3)by exact (length_law true m 3).
    rewrite x,y in e. exact e. }
  destruct h as [u|u];[specialize (cmp 2 u)|specialize (cmp 4 u)];lia.
Qed.

Theorem slip_law : SlipLaw.
Proof.
  apply (proj2 (change_law _)). intros r s i j u v w t h d p x.
  pose proof (same_product _ _ p)as e.
  assert (a:sameBag (Sheet off (timesAll r) r) (Sheet off (timesAll i) i))
    by (rewrite e;now apply sheet_perm).
  pose proof (Permutation_trans (proj1 (proj2 h)) (Permutation_trans a (Permutation_sym (proj1 (proj2 d)))))as b.
  assert (c:sameBag v (Second (timesAll r) s))by exact (proj2 (proj2 h)).
  assert (l:sameBag t (Second (timesAll i) j))by exact (proj2 (proj2 d)).
  rewrite e in c. apply opposite. unfold total,addN.
  rewrite (Permutation_length b),(Permutation_length c),(Permutation_length l).
  pose proof (next_length (timesAll i) _ _ x). lia.
Qed.

Theorem five_law : FiveLaw.
Proof.
  apply (proj2 (change_law _)). intros r s i j u v w t h d p x.
  pose proof (proj2 (both_law _ _ _ _ h))as a.
  pose proof (proj2 (both_law _ _ _ _ d))as b.
  apply opposite. right. unfold hits,three.
  rewrite (proj1 (Permutation_count_occ Nat.eq_dec _ _) a 3),
    (proj1 (Permutation_count_occ Nat.eq_dec _ _) b 3).
  exact (eq_sym (one_three _ _ x)).
Qed.

Lemma tested_pair : PairRoute blank SixTwos blank NewPeak.
Proof.
  destruct witness_law as [_ [_ [ne [x [y z]]]]].
  split;[exact (round_law _ _ _ _ _ _ _ _ x (round_law _ _ _ _ _ _ _ _ y z))|exact ne].
Qed.

Theorem chain_law : ChainLaw.
Proof. intro g. destruct witness_law as [p [q _]].
 apply (proj1 (criterion_law _) g _ _ _ _ p q tested_pair). reflexivity. Qed.

Theorem constant_law : ConstantLaw.
Proof. intros c g. destruct witness_law as [p [q _]].
 apply (proj1 (criterion_law _) g _ _ _ _ p q tested_pair). reflexivity. Qed.

Theorem refute_law : RefuteLaw.
Proof.
  intros f g h. destruct witness_law as [_ [_ [_ [x [y z]]]]].
  exists blank,AfterOne. split;[exact (back_law _ _ _ _ _ (round_law _ _ _ _ _ _ _ _ y z))|exact (h _ _ x)].
Qed.
