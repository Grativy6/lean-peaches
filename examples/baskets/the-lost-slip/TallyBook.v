From Stdlib Require Import Arith Lia Bool List Sorting.Permutation.
Import ListNotations.
Require Import RunNames LineItems BlindTables SecondPeak Overlap Ends PeelBack OddGap Postage.

Definition Score : nat -> nat -> Row -> nat :=
fun x y v => addN (hits v x) (hits v y)
.

Definition NearOne : nat -> nat -> Prop :=
fun x y => both (leN x (successor y)) (leN y (successor x))
.

Definition Tally : nat -> nat -> Row -> nat :=
fun m a v => Score (Crown m (ratio (successor a) two)
  (minus (successor a) (times two (ratio (successor a) two))))
  (Shelf m (ratio (successor a) two)
  (minus (successor a) (times two (ratio (successor a) two)))) v
.

Definition GroupSize : nat -> nat :=
fun a => addN three (minus (successor a) (times two (ratio (successor a) two)))
.

Definition Estimate : nat -> nat -> Row -> nat -> nat :=
fun m a v paid => ratio (minus (successor (Tally m a v)) paid) (GroupSize a)
.

Definition ScoreLaw : Prop :=
allN (fun x => allN (fun y => allRows (fun v => allRows (fun w => implies (neN x y) (implies (Near one v w)
  (NearOne (Score x y v) (Score x y w)))))))
.

Definition PriceLaw : Prop :=
allN (fun m => allN (fun a => allRows (fun r => implies (RangeOK lit m r) (implies (leN five a) (implies (leN (high r) a)
  (eqN (Tally m a (Sheet lit m r)) (times (GroupSize a) (hits r a))))))))
.

Definition DivideLaw : Prop :=
allN (fun k => allN (fun b => allN (fun n => allN (fun x => implies (leN three k) (implies (NearOne (addN b (times k n)) x)
  (eqN (ratio (minus (successor x) b) k) n))))))
.

Definition CountLaw : Prop :=
allN (fun m => allN (fun a => allRows (fun r => allRows (fun s => allRows (fun v => implies (RangeOK lit m r) (implies (leN five a) (implies (leN (high r) a)
  (implies (Near one (unite s (Sheet lit m r)) v)
    (eqN (Estimate m a v (Tally m a s)) (hits r a))))))))))
.

Theorem score_law : ScoreLaw.
Proof.
  intros x y v w ne h. unfold NearOne,leN,successor. split;rewrite <- Nat.add_1_r.
  - exact (Overlap.double_law _ _ _ _ _ ne h).
  - exact (Overlap.double_law _ _ _ _ _ ne (reverse_law _ _ _ h)).
Qed.

Lemma index_form a (lo:5<=a) :
  exists c p:nat, c=(a+1)/2 /\ p=a+1-2*c /\ 3<=c /\ p<=1 /\ a=Span c p.
Proof.
  exists ((a+1)/2),(a+1-2*((a+1)/2)). pose proof (mod2 (a+1)).
  unfold Span,addN,minus,one. lia.
Qed.

Lemma separated m c p (hm:0<m) (hc:3<=c) (hp:p<=1) : Crown m c p <> Shelf m c p.
Proof.
  pose proof (step_less m c p hm ltac:(lia) hp). unfold Shelf,minus.
  assert (0<Step m p) by (unfold Step,times,successor;nia). lia.
Qed.

Lemma block_score m c p b (hm:0<m) (hc:3<=c) (hp:p<=1) (ub:b<=Span c p) :
  Score (Crown m c p) (Shelf m c p) (Strip true m b)=
    if Nat.eq_dec b (Span c p) then 3+p else 0.
Proof.
  assert (c2:2<=c) by lia. destruct (Nat.eq_dec b (Span c p)) as [e|ne].
  - subst b. destruct (proj2 (block_law m c p hm c2 hp)) as [u v].
    unfold Score,addN,lit,eqN,successor,two in *. lia.
  - assert (lower:forall x,In x (Strip true m b) -> x<Shelf m c p).
    { intros x hx. destruct (short_law m c p b x hm c2 hp ltac:(change (b<Span c p);lia) hx) as [k q].
      unfold leN in k. destruct (Nat.eq_dec x (Shelf m c p)) as [e|e];[|lia].
      assert (c=2) by exact (proj1 (q e)). lia. }
    assert (z:Shelf m c p<=Crown m c p) by (unfold Shelf,minus;lia).
    assert (t:hits (Strip true m b) (Crown m c p)=0) by
      (apply hit_none; intro h;specialize (lower _ h);lia).
    assert (j:hits (Strip true m b) (Shelf m c p)=0) by
      (apply hit_none; intro h;specialize (lower _ h);lia).
    unfold Score,addN. now rewrite t,j.
Qed.

Lemma add_score x y u v : Score x y (u++v)=Score x y u+Score x y v.
Proof. unfold Score,addN. rewrite !hits_app. lia. Qed.

Theorem price_law : PriceLaw.
Proof.
  intros m a r ok lo hi. destruct (index_form _ lo) as [c [p [ce [pe [hc [hp e]]]]]].
  pose proof (proj1 (high_iff r a) hi) as u.
  unfold Tally,GroupSize,successor. rewrite <- (Nat.add_1_r a).
  change (Score (Crown m ((a+1)/2) (a+1-2*((a+1)/2))) (Shelf m ((a+1)/2)
    (a+1-2*((a+1)/2))) (Sheet true m r)=(3+(a+1-2*((a+1)/2)))*hits r a).
  rewrite <- ce,<- pe. assert (hm:0<m) by exact (proj1 ok). clear ok hi.
  induction r as [|b t ih].
  - rewrite (eq_refl 0 : hits [] a=0),Nat.mul_0_r. reflexivity.
  - rewrite (eq_refl (Sheet true m (b::t)) : Sheet true m (b::t)=Strip true m b++Sheet true m t).
    rewrite add_score,(ih (fun x h=>u _ (or_intror h))).
    assert (ub:b<=Span c p) by (rewrite <- e;apply u;left;reflexivity).
    rewrite (block_score m c p b hm hc hp ub),<- e.
    unfold hits. cbn [count_occ]. destruct (Nat.eq_dec b a);nia.
Qed.

Theorem divide_law : DivideLaw.
Proof.
  intros k b n x lo [f g]. unfold leN,addN,times,successor,eqN,ratio,minus,three in *.
  symmetry. apply Nat.div_unique with (x+1-b-k*n);lia.
Qed.

Theorem count_law : CountLaw.
Proof.
  intros m a r s v ok lo hi h. apply divide_law.
  - unfold leN,GroupSize,addN. lia.
  - pose proof (price_law _ _ _ ok lo hi) as e. unfold eqN in e.
    rewrite <- e. unfold Tally,addN. rewrite <- add_score.
    apply score_law;[|exact h]. destruct (index_form _ lo) as [c [p [ce [pe [hc [hp _]]]]]].
    unfold successor. rewrite <- (Nat.add_1_r a).
    change (Crown m ((a+1)/2) (a+1-2*((a+1)/2))<>Shelf m ((a+1)/2) (a+1-2*((a+1)/2))).
    rewrite <- ce,<- pe. exact (separated _ _ _ (proj1 ok) hc hp).
Qed.
