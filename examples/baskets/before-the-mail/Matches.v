From Stdlib Require Import Arith Lia Bool List Sorting.Permutation.
Import ListNotations.
Require Import RunNames LineItems BlindTables SecondPeak Overlap Ends PeelBack OddGap Postage TallyBook Labels WhereFrom Twice Shadow Levels OneScale CloseMail RidgeGap SmallCuts.

Definition Caps : Row -> Row -> Prop :=
fun r t =>
  both (leN (addN (hits r two) (hits r three)) (successor (addN (hits t two) (hits t three))))
  (both (leN (addN (hits r two) (hits r four)) (successor (addN (hits t two) (hits t four))))
  (both (leN (addN (hits r three) (hits r four)) (successor (addN (hits t three) (hits t four))))
    (leN (addN (hits r three) (times four (hits r four)))
         (addN three (addN (hits t three) (times four (hits t four)))))))
.

Definition CapsLaw : Prop :=
allN (fun m => allRows (fun r => allRows (fun t => implies (Tight m r t) (implies (Short r) (implies (Short t) (Caps r t))))))
.

Definition TotalsLaw : Prop :=
allRows (fun r => allRows (fun t => implies (Caps r t) (leN (Size r) (successor (Size t)))))
.

Definition TradeLaw : Prop :=
allRows (fun r => allRows (fun t => implies (Short r) (implies (Short t)
 (implies (Caps r t) (implies (Caps t r)
  (implies (eqN (Size r) (Size t)) (implies (ltN (hits t three) (hits r three))
   (StepTo r t))))))))
.

Definition BoundedLaw : Prop :=
allN (fun m => allRows (fun r => allRows (fun t => implies (Tight m r t) (implies (Short r) (implies (Short t) (Shape r t))))))
.

Definition ReduceLaw : Prop :=
allN (fun m => allRows (fun r => allRows (fun t => implies (Tight m r t) (Shape r t))))
.

Lemma invert m r t (h:Tight m r t) : Tight m t r.
Proof. destruct h as [a [b [e p]]]. split;[exact b|]. split;[exact a|].
 split;[symmetry;exact e|exact (reverse_law _ _ _ p)]. Qed.

Theorem caps_law : CapsLaw.
Proof.
  intros m r t h p q.
  assert (hm:0<m)by exact (proj1 (proj1 h)).
  pose proof (small_view_law m r hm p)as u.
  pose proof (small_view_law m t hm q)as v.
  assert (costs:forall a b,a<b->
      CopyAt a m r+CopyAt b m r<=CopyAt a m t+CopyAt b m t+3).
  { intros a b e. exact (Overlap.double_law _ _ _ (m*a) (m*b) ltac:(unfold neN;nia)
       (proj2 (proj2 (proj2 h)))). }
  pose proof (costs 2 3 ltac:(lia)). pose proof (costs 2 6 ltac:(lia)).
  pose proof (costs 3 6 ltac:(lia)). pose proof (costs 4 6 ltac:(lia)).
  unfold Caps,Visible,leN,eqN,both,successor,times,addN,two,three,four,five in *. lia.
Qed.

Theorem totals_law : TotalsLaw.
Proof. intros r t h. unfold Caps,leN,both,successor,Size,addN in *. lia. Qed.

Theorem trade_law : TradeLaw.
Proof.
  intros r t p q g h e b.
  unfold Caps,leN,ltN,Size,eqN,both,addN,times,successor,two,three,four,hits in g,h,e,b.
  destruct (Nat.eq_dec (count_occ Nat.eq_dec r 4) (count_occ Nat.eq_dec t 4)).
  - left. apply (coordinates_law _ _ (short_head 2 r p ltac:(lia) ltac:(lia))
      (short_head 3 t q ltac:(lia) ltac:(lia)));unfold hits,eqN,two,three,four;
      cbn [count_occ];repeat match goal with
      | |- context[if Nat.eq_dec ?x ?y then _ else _] => destruct (Nat.eq_dec x y);try lia
      end;lia.
  - right. apply (coordinates_law _ _ (short_head 4 r p ltac:(lia) ltac:(lia))
      (short_head 3 t q ltac:(lia) ltac:(lia)));unfold hits,eqN,two,three,four;
      cbn [count_occ];repeat match goal with
      | |- context[if Nat.eq_dec ?x ?y then _ else _] => destruct (Nat.eq_dec x y);try lia
      end;lia.
Qed.

Theorem bounded_law : BoundedLaw.
Proof.
  intros m r t h p q.
  pose proof (caps_law m r t h p q) as a.
  pose proof (caps_law _ _ _ (invert _ _ _ h) q p) as b.
  assert (u:Size r=Size t).
  { assert (l:Size r<=S (Size t)) by exact (totals_law _ _ a).
    assert (g:Size t<=S (Size r)) by exact (totals_law _ _ b).
    assert (z:length r-2*(length r/2)=length t-2*(length t/2)) by exact (proj1 (proj2 (proj2 h))).
    assert (sr:length r=Size r)by exact (small_size_law r p).
    assert (st:length t=Size t)by exact (small_size_law t q). pose proof (mod2 (length r)). pose proof (mod2 (length t)). lia. }
  destruct (Nat.lt_trichotomy (hits r 3) (hits t 3)) as [lt|[eq|gt]].
  - right. right. exact (trade_law _ _ q p b a (eq_sym u) lt).
  - left. unfold Caps,leN,Size,both,addN,times,successor,two,three,four in a,b,u.
    apply (coordinates_law _ _ p q);unfold eqN,two,three,four;lia.
  - right. left. exact (trade_law _ _ p q a b u gt).
Qed.

Lemma carry_turn r t x y a (e:Turn x y r t) : Turn x y (a::r) (a::t).
Proof.
  eapply Permutation_trans;[apply perm_swap|].
  eapply Permutation_trans;[|apply perm_swap]. now apply perm_skip.
Qed.

Lemma carry_step r t a (e:StepTo r t) : StepTo (a::r) (a::t).
Proof. destruct e as [p|p];[left|right];now apply carry_turn. Qed.

Lemma lift_shape r t u v a (l:sameBag r (a::u)) (g:sameBag t (a::v))
    (e:Shape u v) : Shape r t.
Proof.
  assert (carry:forall x y,StepTo x y->forall i j,sameBag i (a::x) -> sameBag j (a::y) -> StepTo i j).
  { intros x y b i j f k. destruct (carry_step x y a b)as [p|p];[left|right];
    eapply Permutation_trans;[apply perm_skip;exact f| |apply perm_skip;exact f| ];
    eapply Permutation_trans;[exact p| |exact p| ];apply perm_skip;now apply Permutation_sym. }
  destruct e as [p|[p|p]].
  - left. eapply Permutation_trans;[exact l|]. eapply Permutation_trans;[|exact (Permutation_sym g)]. now apply perm_skip.
  - right. left. exact (carry _ _ p _ _ l g).
  - right. right. exact (carry _ _ p _ _ g l).
Qed.

Lemma smaller m r t u v a (h:Tight m r t) (f:sameBag r (a::u)) (g:sameBag t (a::v)) : Tight m u v.
Proof.
  destruct h as [hr [ht [e b]]].
  split;[exact (stable _ _ _ _ _ hr f)|]. split;[exact (stable _ _ _ _ _ ht g)|]. split.
  - change (length r-2*(length r/2)=length t-2*(length t/2)) in e.
    rewrite (Permutation_length f),(Permutation_length g) in e. cbn [length]in e.
    change (length u-2*(length u/2)=length v-2*(length v/2)).
    pose proof (mod2 (length u)). pose proof (mod2 (S (length u))).
    pose proof (mod2 (length v)). pose proof (mod2 (S (length v))). lia.
  - exact (drop_law _ _ _ (Strip true m a) _ _ (sheet_perm true m _ _ f) (sheet_perm true m _ _ g) b).
Qed.

Lemma peel_max m n : forall r t,length r<=n -> Tight m r t -> Shape r t.
Proof.
 induction n as [n ih] using lt_wf_ind. intros r t limit h.
 destruct (Nat.eq_dec (high r) (high t))as [eq|eq].
 - destruct (Nat.le_gt_cases (high r) 4)as [s|l].
   + apply (bounded_law m r t h).
     * split;[intros a p;exact (proj1 (proj2 (proj1 h) a p))|exact s].
     * split;[intros a p;exact (proj1 (proj2 (proj1 (proj2 h)) a p))|rewrite <-eq;exact s].
   + assert (ar:In (high r) r).
     { apply high_in. destruct r;[change (0>4)in l|cbn];lia. }
     assert (at':In (high r) t).
     { rewrite eq. apply high_in. destruct t;[change (high r=0)in eq|cbn];lia. }
     pose proof (cut_step _ _ ar) as f. pose proof (cut_step _ _ at')as g.
     pose proof (Permutation_length f) as e. cbn [length] in e.
     apply (lift_shape _ _ _ _ _ f g).
     apply (ih (length (eraseOne (high r) r)) ltac:(lia));[lia|exact (smaller _ _ _ _ _ _ h f g)].
 - assert (high r<=4 /\ high t<=4).
   { destruct (Nat.lt_ge_cases (high r) (high t)).
     - assert (high t<=4)by exact (max_law _ _ _ (invert _ _ _ h) H). lia.
     - assert (high r<=4)by exact (max_law _ _ _ h ltac:(unfold ltN;lia)). lia. }
   apply (bounded_law m r t h).
   + split;[intros a p;exact (proj1 (proj2 (proj1 h) a p))|exact (proj1 H)].
   + split;[intros a p;exact (proj1 (proj2 (proj1 (proj2 h)) a p))|exact (proj2 H)].
Qed.

Theorem reduce_law : ReduceLaw.
Proof. intros m r t h. exact (peel_max m (length r) r t (Nat.le_refl _) h). Qed.
