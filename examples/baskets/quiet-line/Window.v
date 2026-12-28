From Stdlib Require Import Arith Bool List Lia.
Require Import RunNames Retired CompleteTable Keep.

Definition greater (u v : nat) := Nat.max u v.
Definition Width : nat -> Ledger -> Seen -> nat :=
fun n l x => subN (upper n l x) (lower n l x)
.

Definition UnderAt : nat -> Rule -> Rule -> Seen -> nat -> Prop :=
fun n a b s r => allSeen (fun x => allSeen (fun y => implies (Part n x s)
  (implies (Part n y s) (leN (addN (a x) (b y)) (addN (count n s) r)))))
.

Definition Under : nat -> Rule -> Rule -> nat -> Prop :=
fun n a b r => allSeen (fun s => UnderAt n a b s r)
.

Definition Across : nat -> Rule -> Rule -> nat -> Prop :=
fun n a c r => Under n a (Other n c) r
.

Definition AnyAt : nat -> Ledger -> Ledger -> Seen -> nat -> Prop :=
fun n l m s r => allRule (fun a => allRule (fun c =>
  implies (Completion n l a) (implies (Completion n m c)
    (UnderAt n a (Other n c) s r))))
.

Definition Compatible : nat -> Ledger -> Ledger -> nat -> nat -> Prop :=
fun n l m p q => someRule (fun a => someRule (fun c =>
  both (Completion n l a) (both (Completion n m c)
    (both (Across n a c p) (Across n c a q)))))
.

Definition CrossRows : nat -> Ledger -> Ledger -> nat -> Prop :=
fun n l m p => allSeen (fun x => allN (fun u => allSeen (fun y => allN (fun v =>
  implies (has l x u) (implies (has m y v) (leN u (addN (addN v (gap n x y)) p)))))))
.

Definition Closest : nat -> Ledger -> Ledger -> Rule :=
fun n l m x => greater (lower n l x) (least (upper n l x) (lower n m x))
.

Definition InterimA : nat -> Ledger -> nat -> Rule :=
fun n l p x => least (upper n l x) (addN (lower n l x) p)
.

Definition InterimB : nat -> Ledger -> nat -> nat -> Rule :=
fun n l p q x => least (Other n (InterimA n l p) x) (addN (Other n (upper n l) x) q)
.

Definition Buffered : nat -> Ledger -> Rule -> Rule -> nat -> nat -> Prop :=
fun n l a b p q => both (both (Up n a) (Up n b)) (both (Safe n a b)
  (allRule (fun c => implies (Completion n l c)
    (both (Under n a (Other n c) p) (Under n c b q)))))
.

Definition Respects : nat -> Ledger -> Rule -> Rule -> Prop :=
fun n l a b => allSeen (fun x => allN (fun u => implies (has l x u)
  (both (eqN (a x) u) (eqN (addN u (b x)) (count n x)))))
.

Definition CanPause : nat -> Ledger -> nat -> nat -> nat -> Prop :=
fun n l p q w => someRule (fun a => someRule (fun b =>
  both (Buffered n l a b p q) (both (Respects n l a b)
    (allSeen (fun x => leN (count n x) (addN (addN (a x) (b x)) w))))))
.

Definition PeakLaw : Prop :=
allN (fun n => allLedger (fun l => allLedger (fun m => implies (Extends n l)
  (implies (Extends n m) (allSeen (fun x => allN (fun p =>
    iffP (AnyAt n l m x p) (leN (upper n l x) (addN (lower n m x) p)))))))))
.

Definition AgreementLaw : Prop :=
allN (fun n => allLedger (fun l => allLedger (fun m =>
  implies (Extends n l) (implies (Extends n m)
    (allN (fun p => allN (fun q => iffP (Compatible n l m p q)
      (both (CrossRows n l m p) (CrossRows n m l q)))))))))
.

Definition MergeLaw : Prop :=
allN (fun n => allLedger (fun l => allLedger (fun m =>
  implies (Extends n l) (implies (Extends n m)
    (iffP (Compatible n l m zero zero)
      (someRule (fun a => both (Completion n l a) (Completion n m a))))))))
.

Definition WidthLaw : Prop :=
allN (fun n => allLedger (fun l => implies (Extends n l)
  (allSeen (fun x => allN (fun p => iffP (AnyAt n l l x p) (leN (Width n l x) p))))))
.

Definition BuildLaw : Prop :=
allN (fun n => allLedger (fun l => implies (Extends n l)
  (allN (fun p => allN (fun q => both (Buffered n l (InterimA n l p) (InterimB n l p q) p q)
    (Respects n l (InterimA n l p) (InterimB n l p q)))))))
.

Definition HoldLaw : Prop :=
allN (fun n => allLedger (fun l => implies (Extends n l)
  (allN (fun p => allN (fun q => allSeen (fun s =>
    eqN (addN (addN (InterimA n l p s) (InterimB n l p q s))
       (subN (Width n l s) (addN p q))) (count n s)))))))
.

Definition TradeLaw : Prop :=
allN (fun n => allLedger (fun l => implies (Extends n l)
  (allN (fun p => allN (fun q => allN (fun w => iffP (CanPause n l p q w)
    (allSeen (fun x => leN (Width n l x) (addN (addN p q) w)))))))))
.

Definition FullLaw : Prop :=
allN (fun n => allLedger (fun l => implies (Extends n l)
  (allN (fun r => iffP (CanPause n l r r zero)
    (allSeen (fun x => leN (Width n l x) (double r)))))))
.

Definition KeepLaw : Prop :=
allN (fun n => allLedger (fun l => allRule (fun a => implies (Completion n l a)
  (iffP (KeepAll n l a) (CanPause n l zero zero zero)))))
.

Definition TrustLaw : Prop :=
allN (fun n => allLedger (fun l => allRule (fun a => implies (Completion n l a)
  (iffP (KeepAll n l a) (allSeen (fun s => AnyAt n l l s zero))))))
.

Lemma whole n l (e : Extends n l) :
    Completion n l (lower n l) /\ Completion n l (upper n l).
Proof. exact (envelope_law n l (proj1 (CompleteTable.exact_law n l) e)). Qed.

Lemma facts n l a (c : Completion n l a) :
    Up n a /\ Up n (Other n a) /\ forall x, a x <= count n x.
Proof.
  destruct c as [_ [b r]].
  destruct (proj1 (valid_law n a b (proj1 r)) (proj2 r)) as [aUp bUp].
  split. exact aUp. split.
  - intros x y part.
    pose proof (other_law n _ _ r x) as bx. pose proof (other_law n _ _ r y) as by'.
    unfold eqN in bx,by'. rewrite <- bx,<- by'. exact (bUp _ _ part).
  - intro x. pose proof (proj1 r x) as h. unfold eqN,addN in h. lia.
Qed.

Lemma squeeze n l a (c : Completion n l a) x : lower n l x <= a x /\ a x <= upper n l x.
Proof. exact (limits n l a c x). Qed.

Lemma crossed n l m a b (c : Completion n l a) (d : Completion n m b) (s : Seen) p :
    UnderAt n a (Other n b) s p <-> a s <= b s + p.
Proof.
  pose proof (proj2 (proj2 (facts n m b d)) s) as h.
  split.
  - intro ok. pose proof (ok s s (self _ _) (self _ _)) as z.
    unfold leN,addN,Other,subN in z. lia.
  - intros z x y hx hy.
    pose proof (proj1 (facts n l a c) x s hx) as i.
    pose proof (proj1 (proj2 (facts n m b d)) y s hy) as j.
    unfold leN,addN,Other,subN in i,j |- *. lia.
Qed.

Theorem peak_law : PeakLaw.
Proof.
  intros n l m okL okM s p. split.
  - intro h. pose proof (proj2 (whole _ _ okL)) as a. pose proof (proj1 (whole _ _ okM)) as b.
    exact (proj1 (crossed _ _ _ _ _ a b s p) (h _ _ a b)).
  - intros h a b c d. apply (proj2 (crossed _ _ _ _ _ c d s p)).
    pose proof (proj2 (squeeze _ _ _ c s)) as u. pose proof (proj1 (squeeze _ _ _ d s)) as v.
    unfold leN,addN in h. lia.
Qed.

Lemma closestFits n l m (x : Extends n l) (y : Extends n m) :
    Completion n l (Closest n l m).
Proof.
  destruct (whole _ _ x) as [a b]. pose proof (proj1 (whole _ _ y)) as c.
  split.
  - intros u v row. pose proof (proj1 a _ _ row) as ha. pose proof (proj1 b _ _ row) as hb.
    unfold Closest,greater,least,eqN in *. lia.
  - apply (proj2 (rule_law n _)).
    destruct (proj1 (rule_law n _) (proj2 a)) as [za da].
    destruct (proj1 (rule_law n _) (proj2 b)) as [zb db].
    destruct (proj1 (rule_law n _) (proj2 c)) as [zc dc].
    split.
    + unfold Closest,greater,least,eqN in *. rewrite za,zb,zc. lia.
    + intros i j. specialize (da i j). specialize (db i j). specialize (dc i j).
      unfold leN,Closest,greater,least,addN in *. lia.
Qed.

Lemma localDistance n l m (ok : Extends n l) p (rows : CrossRows n l m p) s :
    lower n l s <= upper n m s + p.
Proof.
  pose proof (proj1 (whole _ _ ok)) as a.
  enough (lower n l s - p <= upper n m s) by lia.
  apply (proj2 (proj2 (fence_law n m _ _))). split.
  - pose proof (proj2 (proj2 (facts _ _ _ a)) s). unfold leN. lia.
  - intros y v mem. enough (lower n l s <= v + gap n s y + p) by (unfold leN,addN;lia).
    apply (proj2 (proj1 (fence_law _ _ _ _))). intros x u k.
    pose proof (rows _ _ _ _ k mem) as r.
    pose proof (triangle_law n x s y) as t.
    unfold leN,addN in r,t |- *. lia.
Qed.

Lemma witnessRows n p l m a b (x : Completion n l a) (y : Completion n m b) (c : Across n a b p) :
    CrossRows n l m p.
Proof.
  intros i u j v hi hj.
  pose proof (proj1 (crossed _ _ _ _ _ x y i p) (c i)) as r.
  pose proof (proj2 (proj1 (rule_law n _) (proj2 y)) i j) as d.
  pose proof (proj1 x _ _ hi) as e. pose proof (proj1 y _ _ hj) as f.
  unfold leN,addN,eqN in *. lia.
Qed.

Lemma chosen n p l m (x : Extends n l) (y : Extends n m) (z : CrossRows n l m p) :
    Across n (Closest n l m) (Closest n m l) p.
Proof.
  intro s. apply (proj2 (crossed _ _ _ _ _ (closestFits _ _ _ x y) (closestFits _ _ _ y x) s p)).
  pose proof (localDistance _ _ _ x _ z s). unfold Closest,greater,least. lia.
Qed.

Theorem agreement_law : AgreementLaw.
Proof.
  intros n l m a b p q. split.
  - intros [i [j [x [y [r s]]]]].
    exact (conj (witnessRows _ _ _ _ _ _ x y r) (witnessRows _ _ _ _ _ _ y x s)).
  - intros [x y]. exists (Closest n l m),(Closest n m l).
    exact (conj (closestFits _ _ _ a b) (conj (closestFits _ _ _ b a)
      (conj (chosen _ _ _ _ a b x) (chosen _ _ _ _ b a y)))).
Qed.

Theorem merge_law : MergeLaw.
Proof.
  intros n l m _ _. split.
  - intros [a [b [x [y [i j]]]]]. exists a. split. assumption. split.
    + intros s u h. pose proof (proj1 y _ _ h) as t.
      pose proof (proj1 (crossed _ _ _ _ _ x y s 0) (i s)) as v.
      pose proof (proj1 (crossed _ _ _ _ _ y x s 0) (j s)) as w.
      unfold eqN in *. lia.
    + exact (proj2 x).
  - intros [a [x y]]. exists a,a. split. assumption. split. assumption. split.
    + intro s. apply (proj2 (crossed _ _ _ _ _ x y s 0)). lia.
    + intro s. apply (proj2 (crossed _ _ _ _ _ y x s 0)). lia.
Qed.

Theorem width_law : WidthLaw.
Proof.
  intros n l e x p. unfold iffP. rewrite (peak_law n l l e e x p). unfold Width,subN,leN,addN. lia.
Qed.

Lemma restrictions n p q l a b (ok : Extends n l) (r : Buffered n l a b p q) s :
    a s <= lower n l s + p /\ b s <= (count n s - upper n l s) + q.
Proof.
  destruct (whole _ _ ok) as [lo hi].
  pose proof (proj2 (proj2 (facts _ _ _ lo)) s).
  pose proof (proj2 (proj2 (facts _ _ _ hi)) s).
  pose proof (proj1 (proj2 (proj2 r) _ lo) s s s (self _ _) (self _ _)) as u.
  pose proof (proj2 (proj2 (proj2 r) _ hi) s s s (self _ _) (self _ _)) as v.
  unfold leN,addN,Other,subN in u,v. lia.
Qed.

Theorem build_law : BuildLaw.
Proof.
  intros n l ok p q. destruct (whole _ _ ok) as [lo hi].
  destruct (facts _ _ _ lo) as [la [lb lc]]. destruct (facts _ _ _ hi) as [ua [ub uc]].
  assert (upA : Up n (InterimA n l p)).
  { intros x y h. specialize (la _ _ h). specialize (ua _ _ h).
    unfold leN,InterimA,least,addN in *. lia. }
  assert (upB : Up n (InterimB n l p q)).
  { intros x y h. specialize (lb _ _ h). specialize (ub _ _ h).
    unfold leN,InterimB,Other,subN,InterimA,least,addN in *. lia. }
  split.
  - split. exact (conj upA upB). split.
    + intros s x y hx hy. pose proof (upA x s hx) as u. pose proof (upB y s hy) as v.
      specialize (uc s). unfold leN,InterimB,Other,subN,InterimA,least,addN in u,v |- *. lia.
    + intros c h. pose proof (facts _ _ _ h) as e. split.
      * intros s x y hx hy. pose proof (upA x s hx) as u.
        pose proof (proj1 (proj2 e) y s hy) as v.
        pose proof (proj1 (squeeze _ _ _ h s)) as k.
        pose proof (proj2 (proj2 e) s) as cap.
        unfold leN,InterimA,Other,subN,least,addN in u,v |- *. lia.
      * intros s x y hx hy. pose proof (proj1 e x s hx) as u. pose proof (upB y s hy) as v.
        pose proof (proj2 (squeeze _ _ _ h s)) as k. specialize (uc s).
        unfold leN,InterimB,Other,subN,least,addN in u,v |- *. lia.
  - intros s v mem. pose proof (proj1 lo _ _ mem) as i. pose proof (proj1 hi _ _ mem) as j.
    specialize (uc s). unfold both,eqN,InterimB,Other,subN,InterimA,least,addN in i,j |- *. lia.
Qed.

Theorem hold_law : HoldLaw.
Proof.
  intros n l ok p q s.
  pose proof (proj2 (proj2 (facts _ _ _ (proj2 (whole _ _ ok)))) s).
  pose proof (proj2 (squeeze _ _ _ (proj1 (whole _ _ ok)) s)).
  unfold eqN,Width,InterimB,Other,subN,InterimA,least,addN. lia.
Qed.

Theorem trade_law : TradeLaw.
Proof.
  intros n l ok p q w. split.
  - intros [a [b [r [_ use]]]] s.
    destruct (restrictions _ _ _ _ _ _ ok r s) as [u v].
    specialize (use s). pose proof (proj2 (proj2 (facts _ _ _ (proj2 (whole _ _ ok)))) s).
    unfold leN,Width,subN,addN in use |- *. lia.
  - intro test. destruct (build_law n l ok p q) as [h keep].
    exists (InterimA n l p),(InterimB n l p q). split. exact h. split. exact keep.
    intro s. pose proof (hold_law n l ok p q s) as i. specialize (test s).
    unfold eqN,leN,subN,addN in i,test |- *. lia.
Qed.

Theorem full_law : FullLaw.
Proof. intros n l ok r. pose proof (trade_law n l ok r r 0) as h.
  unfold addN in h. rewrite Nat.add_0_r in h. exact h. Qed.

Theorem trust_law : TrustLaw.
Proof.
  intros n l a c. pose proof (ex_intro (Completion n l) a c) as ok.
  unfold iffP. rewrite <- (Keep.exact_law n l a c). split.
  - intros unique s. apply (proj2 (peak_law n l l ok ok s 0)).
    pose proof (unique _ (proj1 (whole _ _ ok)) s) as u.
    pose proof (unique _ (proj2 (whole _ _ ok)) s) as v.
    unfold leN,addN,eqN in *. lia.
  - intros all g h s. pose proof (proj1 (peak_law n l l ok ok s 0) (all s)) as bound.
    destruct (squeeze _ _ _ c s) as [a1 a2]. destruct (squeeze _ _ _ h s) as [b1 b2].
    unfold leN,addN,eqN in *. lia.
Qed.

Theorem keep_law : KeepLaw.
Proof.
  intros n l a c. pose proof (ex_intro (Completion n l) a c) as ok.
  destruct (trust_law n l a c) as [to from].
  destruct (trade_law n l ok 0 0 0) as [left right]. split.
  - intro h. apply right. intro s. exact (proj1 (width_law n l ok s 0) (to h s)).
  - intro h. apply from. intro s. exact (proj2 (width_law n l ok s 0) (left h s)).
Qed.
