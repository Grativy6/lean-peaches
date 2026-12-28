From Stdlib Require Import Arith Lia.
Require Import RunNames LineItems.

Fixpoint accMass (a : View) (j : nat) :=
  match j with 0 => 0 | S i => accMass a i + a i end.

Definition subN (x y : nat) := x - y.

Fixpoint takeEdge (r : View) (j : nat) :=
  match j with 0 => 0 | S i => Nat.min (r i - takeEdge r i) (r (S i)) end.

Definition Pad : nat -> View -> View :=
fun n a i => choose (sameN i n) zero (a i)
.

Definition Old : nat -> View -> View :=
fun n a => accMass (Pad n a)
.

Definition Ledger : nat -> View -> View -> View -> View -> View -> Prop :=
fun n a b s t f => both (eqN (f zero) zero)
  (both (allN (fun i => implies (leN i n)
    (eqN (Pad n a i) (addN (addN (s i) (t i)) (f (successor i))))))
  (both (eqN (b zero) (s zero))
  (both (allN (fun i => implies (ltN i n)
    (eqN (b (successor i)) (addN (addN (s (successor i)) (t i)) (f i)))))
    (eqN (b (successor n)) (f n)))))
.

Definition Flows : nat -> View -> View -> View -> Prop :=
fun n a b f => someMap (fun s => someMap (fun t => Ledger n a b s t f))
.

Definition Total : nat -> View -> View -> Prop :=
fun n a b => eqN (Old n a (successor n)) (accMass b (successor (successor n)))
.

Definition Fits : nat -> View -> View -> Prop :=
fun n a b => both (Total n a b)
  (allN (fun i => implies (leN i n) (both
    (leN (accMass b (successor i)) (Old n a (successor i)))
    (leN (Old n a i) (accMass b (successor (successor i)))))))
.

Definition LocalCuts : nat -> View -> View -> View -> Prop :=
fun n a b f => both (Total n a b) (both (eqN (f zero) zero)
  (allN (fun i => implies (leN i n) (both
    (leN (Old n a i) (addN (accMass b (successor i)) (f i)))
    (leN (addN (addN (accMass b (successor i)) (f i)) (f (successor i)))
      (Old n a (successor i)))))))
.

Definition Stays : nat -> View -> View -> View -> View :=
fun n a b f i => subN (addN (accMass b (successor i)) (f i)) (Old n a i)
.

Definition Singles : nat -> View -> View -> View -> View :=
fun n a b f i => subN (Old n a (successor i))
  (addN (addN (accMass b (successor i)) (f i)) (f (successor i)))
.

Definition Base : nat -> View -> View -> View :=
fun n a b i => subN (Old n a i) (accMass b (successor i))
.

Definition Room : nat -> View -> View -> View :=
fun n a b => Singles n a b (Base n a b)
.

Definition Trade : nat -> View -> View -> Prop :=
fun n r z => both (eqN (z zero) zero) (allN (fun i => implies (leN i n)
  (leN (addN (z i) (z (successor i))) (r i))))
.

Definition Lift : nat -> View -> View -> View -> View :=
fun n a b z i => addN (Base n a b i) (z i)
.

Definition Extra : nat -> View -> View -> View -> View :=
fun n a b f i => subN (f i) (Base n a b i)
.

Definition Amount : nat -> View -> nat :=
fun n f => accMass f (successor n)
.

Definition Limit : nat -> View -> nat :=
fun n r => Amount n (takeEdge r)
.

Definition Clipped : View -> nat -> View :=
fun r k i => subN (least k (Amount i (takeEdge r))) (least k (accMass (takeEdge r) i))
.

Definition Price : nat -> View -> View -> Prop :=
fun n r c => both (allN (fun i => implies (leN i n)
  (either (eqN (c i) zero) (eqN (c i) (r i)))))
  (allN (fun i => implies (ltN i n)
    (either (eqN (c i) (r i)) (eqN (c (successor i)) (r (successor i))))))
.

Definition Low : nat -> View -> View -> nat :=
fun n a b => Amount n (Base n a b)
.

Definition High : nat -> View -> View -> nat :=
fun n a b => addN (Low n a b) (Limit n (Room n a b))
.

Definition Occurs : nat -> View -> View -> nat -> Prop :=
fun n a b k => someMap (fun f => both (Flows n a b f) (eqN (Amount n f) k))
.

Definition Apart : nat -> View -> Prop :=
fun n r => allN (fun i => implies (ltN i n)
  (either (eqN (r i) zero) (eqN (r (successor i)) zero)))
.

Definition UniqueLedger : nat -> View -> View -> Prop :=
fun n a b => allMap (fun s => allMap (fun t => allMap (fun f =>
  allMap (fun u => allMap (fun v => allMap (fun g =>
  implies (Ledger n a b s t f) (implies (Ledger n a b u v g)
    (allN (fun i => implies (leN i n)
      (both (eqN (s i) (u i)) (both (eqN (t i) (v i)) (eqN (f i) (g i)))))))))))))
.

Definition Plan : nat -> View -> View -> nat -> View :=
fun n a b k => Lift n a b (Clipped (Room n a b) (subN k (Low n a b)))
.

Definition Pulse : nat -> nat -> View :=
fun i k j => choose (sameN j (successor i)) k zero
.

Definition BalanceLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun b => allMap (fun s => allMap (fun t => allMap (fun f => allN (fun i =>
  implies (Ledger n a b s t f) (implies (leN i n)
    (both (eqN (addN (accMass b (successor i)) (f i)) (addN (Old n a i) (s i)))
      (eqN (Old n a (successor i))
        (addN (addN (addN (accMass b (successor i)) (f i)) (f (successor i))) (t i))))))))))))
.

Definition RecoverLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun b => allMap (fun s => allMap (fun t => allMap (fun f => allN (fun i =>
  implies (Ledger n a b s t f) (implies (leN i n)
    (both (eqN (s i) (Stays n a b f i)) (eqN (t i) (Singles n a b f i)))))))))))
.

Definition CutsLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun b => allMap (fun f =>
  iffP (Flows n a b f) (LocalCuts n a b f)))))
.

Definition BaselineLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun b =>
  iffP (Fits n a b) (Ledger n a b (Stays n a b (Base n a b)) (Room n a b) (Base n a b)))))
.

Definition ReportsLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun b =>
  iffP (someMap (fun f => Flows n a b f)) (Fits n a b))))
.

Definition LiftLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun b => allMap (fun z =>
  iffP (Flows n a b (Lift n a b z)) (both (Fits n a b) (Trade n (Room n a b) z))))))
.

Definition AllLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun b => allMap (fun f =>
  implies (Flows n a b f) (both (Trade n (Room n a b) (Extra n a b f))
    (allN (fun i => implies (leN i n) (eqN (f i) (Lift n a b (Extra n a b f) i)))))))))
.

Definition GreedyLaw : Prop :=
allN (fun n => allMap (fun r =>
  Trade n r (takeEdge r)))
.

Definition CeilingLaw : Prop :=
allN (fun n => allMap (fun r => allMap (fun z => allMap (fun c =>
  implies (Trade n r z) (implies (Price n r c) (leN (Amount n z) (Amount n c)))))))
.

Definition CoverLaw : Prop :=
allN (fun n => allMap (fun r =>
  someMap (fun c => both (Price n r c) (eqN (Amount n c) (Limit n r)))))
.

Definition ClipLaw : Prop :=
allN (fun n => allMap (fun r => allN (fun k =>
  both (Trade n r (Clipped r k)) (eqN (Amount n (Clipped r k)) (least k (Limit n r))))))
.

Definition RangeLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun b => allN (fun k =>
  iffP (Occurs n a b k) (both (Fits n a b)
    (both (leN (Low n a b) k) (leN k (High n a b))))))))
.

Definition GapLaw : Prop :=
allN (fun n => allMap (fun r =>
  iffP (eqN (Limit n r) zero) (Apart n r)))
.

Definition UniqueLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun b =>
  implies (Fits n a b) (iffP (UniqueLedger n a b) (Apart n (Room n a b))))))
.

Definition CountLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun b =>
  implies (Fits n a b) (iffP (UniqueLedger n a b) (eqN (Low n a b) (High n a b))))))
.

Definition PlanLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun b => allN (fun k =>
  iffP (Occurs n a b k)
    (both (Ledger n a b (Stays n a b (Plan n a b k)) (Singles n a b (Plan n a b k)) (Plan n a b k))
      (eqN (Amount n (Plan n a b k)) k))))))
.

Definition InvoiceLaw : Prop :=
allN (fun n => allMap (fun r => allMap (fun z => allMap (fun c =>
  implies (Trade n r z) (implies (Price n r c)
    (implies (eqN (Amount n z) (Amount n c)) (eqN (Amount n z) (Limit n r))))))))
.

Definition WindowLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun b => allN (fun i => allN (fun k =>
  implies (ltN i n) (iffP
    (someMap (fun f => both (Flows n a b f) (eqN (f (successor i)) k)))
    (both (Fits n a b)
      (both (leN (Base n a b (successor i)) k)
        (leN k (addN (Base n a b (successor i)) (least (Room n a b i) (Room n a b (successor i)))))))))))))
.



Lemma old_step n a i : Old n a (S i)=Old n a i+Pad n a i.
Proof. reflexivity. Qed.

Lemma pad_end n a : Pad n a n=0.
Proof. unfold Pad,choose,sameN. rewrite Nat.eqb_refl. reflexivity. Qed.

Theorem balance_law : BalanceLaw.
Proof.
  intros n a b s t f i h hi.
  unfold Ledger,both,eqN,leN,ltN,allN,implies,addN,successor,zero in h.
  unfold leN in hi. unfold both,eqN,addN,successor.
  destruct h as [start [rows [first [step last]]]].
  assert (cross:accMass b (S i)+f i=Old n a i+s i).
  { induction i as [|i ih].
    - change (0+b 0+f 0=0+s 0). lia.
    - specialize (ih (ltac:(lia))). specialize (rows i (ltac:(lia))).
      specialize (step i hi). rewrite old_step.
      change (accMass b (S i)+b (S i)+f (S i)=Old n a i+Pad n a i+s (S i)).
      lia. }
  specialize (rows i hi). rewrite old_step. lia.
Qed.

Theorem recover_law : RecoverLaw.
Proof.
  intros n a b s t f i h hi. pose proof (balance_law _ _ _ _ _ _ i h hi) as c.
  unfold Stays,Singles,both,eqN,subN,successor,addN in *. lia.
Qed.

Lemma cuts_of n a b s t f (h:Ledger n a b s t f) : LocalCuts n a b f.
Proof.
  unfold LocalCuts,Total,allN,both,eqN,leN,implies,addN,successor,zero.
  split.
  - pose proof (balance_law _ _ _ _ _ _ n h (Nat.le_refl n)) as q.
    pose proof (proj1 (proj2 h) n (Nat.le_refl _)) as p.
    pose proof (proj2 (proj2 (proj2 (proj2 h)))) as last.
    unfold both,eqN,successor,addN in q,p,last. rewrite pad_end in p.
    change (Old n a (S n)=accMass b (S n)+b (S n)). lia.
  - split;[exact (proj1 h)|]. intros i hi.
    pose proof (balance_law _ _ _ _ _ _ i h hi) as p.
    unfold both,eqN,successor,addN in p. lia.
Qed.

Lemma from_cuts n a b f (p:LocalCuts n a b f) :
  Ledger n a b (Stays n a b f) (Singles n a b f) f.
Proof.
  unfold LocalCuts,Total,allN,both,eqN,leN,implies,addN,successor,zero in p.
  destruct p as [total [first cuts]].
  unfold Ledger,Stays,Singles,both,eqN,allN,implies,leN,ltN,subN,addN,successor,zero.
  split;[exact first|]. split.
  - intros i hi. specialize (cuts i hi). rewrite old_step in cuts |- *. lia.
  - split.
    + change (b 0=0+b 0+f 0-0). lia.
    + split.
      * intros i hi. pose proof (cuts i (ltac:(lia))) as pre.
        specialize (cuts (S i) hi). cbn [accMass] in cuts,pre |- *. lia.
      * specialize (cuts n (Nat.le_refl _)).
        pose proof (old_step n a n) as r. rewrite pad_end in r.
        change (Old n a (S n)=accMass b (S n)+b (S n)) in total. lia.
Qed.

Theorem cuts_law : CutsLaw.
Proof.
  intros n a b f. split.
  - intros [s [t h]]. exact (cuts_of _ _ _ _ _ _ h).
  - intro p. exists (Stays n a b f),(Singles n a b f). exact (from_cuts _ _ _ _ p).
Qed.

Lemma fits_of n a b f (h:LocalCuts n a b f) : Fits n a b.
Proof.
  unfold LocalCuts,Total,allN,both,eqN,leN,implies,addN,successor,zero in h.
  destruct h as [total [_ cuts]].
  unfold Fits,Total,allN,both,eqN,leN,implies,successor.
  split;[exact total|]. intros i hi.
  pose proof (cuts i hi) as q.
  destruct (Nat.eq_dec i n) as [e|e].
  - subst i. pose proof (old_step n a n). lia.
  - specialize (cuts (S i) (ltac:(lia))). cbn [accMass] in cuts,q |- *. lia.
Qed.

Lemma base_ok n a b (p:Fits n a b) : LocalCuts n a b (Base n a b).
Proof.
  unfold Fits,Total,allN,both,eqN,leN,implies,successor in p.
  destruct p as [total cuts].
  unfold LocalCuts,Total,allN,both,eqN,leN,implies,addN,Base,successor,subN,zero.
  split;[exact total|]. split;[reflexivity|].
  intros i hi. specialize (cuts i hi). pose proof (old_step n a i).
  cbn [accMass] in cuts |- *. lia.
Qed.

Theorem baseline_law : BaselineLaw.
Proof.
  intros n a b. split.
  - intro h. exact (from_cuts _ _ _ _ (base_ok _ _ _ h)).
  - intro h. exact (fits_of _ _ _ _ (cuts_of _ _ _ _ _ _ h)).
Qed.

Theorem reports_law : ReportsLaw.
Proof.
  intros n a b. split.
  - intros [f h]. exact (fits_of _ _ _ _ (proj1 (cuts_law _ _ _ _) h)).
  - intro p. exists (Base n a b),(Stays n a b (Base n a b)),(Room n a b).
    exact (proj1 (baseline_law _ _ _) p).
Qed.

Theorem lift_law : LiftLaw.
Proof.
  intros n a b z. split.
  - intro p. pose proof (proj1 (cuts_law _ _ _ _) p) as h.
    split;[exact (fits_of _ _ _ _ h)|]. split.
    + pose proof (proj1 (proj2 h)) as t. unfold Lift,eqN,addN,zero in *. lia.
    + intros i hi. pose proof (proj2 (proj2 h) i hi) as c.
      unfold Lift,both,leN,addN,successor in c.
      unfold Room,Singles,leN,addN,subN,successor. lia.
  - intros [p t]. apply (proj2 (cuts_law _ _ _ _)).
    pose proof (base_ok _ _ _ p) as u. split;[exact (proj1 p)|]. split.
    + pose proof (proj1 (proj2 u)) as l. pose proof (proj1 t) as r.
      unfold Lift,eqN,addN,zero in *. lia.
    + intros i hi. pose proof (proj2 (proj2 u) i hi) as v. specialize (proj2 t i hi) as w.
      unfold Room,Singles,leN,addN,subN,successor in w.
      unfold both,leN,addN,successor in v. unfold Lift,both,leN,addN,successor. lia.
Qed.

Theorem all_law : AllLaw.
Proof.
  intros n a b f p. pose proof (proj1 (cuts_law _ _ _ _) p) as h.
  assert (lo:forall i,i<=S n -> Base n a b i <= f i).
  { intros i hi. unfold Base,subN,successor. destruct (Nat.eq_dec i (S n)) as [->|e].
    - pose proof (proj1 h) as q. unfold Total,eqN,successor in q. lia.
    - assert (l:i<=n) by lia. pose proof (proj1 (proj2 (proj2 h) i l)) as q.
      unfold leN,addN,successor in q. lia. }
  split.
  - split.
    + pose proof (proj1 (proj2 h)) as t. unfold Extra,eqN,subN,zero in *. lia.
    + intros i hi. pose proof (proj2 (proj2 h) i hi) as t.
      unfold both,leN,addN,successor in t. unfold leN in hi.
      pose proof (lo i (ltac:(lia))). pose proof (lo (S i) (ltac:(lia))).
      unfold Room,Singles,Extra,leN,addN,subN,successor. lia.
  - intros i hi. unfold leN in hi. specialize (lo i (ltac:(lia))).
    unfold Lift,Extra,eqN,addN,subN. lia.
Qed.

Lemma edge_step (r:View) i :
    takeEdge r (S i)=Nat.min (r i - takeEdge r i) (r (S i)).
Proof. reflexivity. Qed.

Lemma amount_step (f:View) i :
    Amount (S i) f=Amount i f+f (S i).
Proof. reflexivity. Qed.

Lemma amount_zero (f:View) : Amount 0 f=f 0.
Proof. reflexivity. Qed.

Lemma edge_bound (r:View) i : takeEdge r i<=r i.
Proof.
  destruct i;[apply Nat.le_0_l|rewrite edge_step;apply Nat.le_min_r].
Qed.

Theorem greedy_law : GreedyLaw.
Proof.
  intros n r. split;[reflexivity|]. intros i hi. unfold leN,addN,successor.
  rewrite edge_step. pose proof (edge_bound r i). lia.
Qed.

Lemma cost_bound n r z c (h:Trade n r z) (p:Price n r c) :
    Amount n z <= Amount n c /\ (c n=r n -> Amount n z+r n <= Amount n c+z n).
Proof.
  unfold Trade,allN,implies,eqN,leN,both,addN,zero,successor in h.
  unfold Price,allN,implies,eqN,leN,ltN,both,either,zero,successor in p.
  induction n as [|n ih].
  - rewrite !amount_zero. lia.
  - destruct h as [start h]. destruct p as [coins cover].
    assert (earlier:forall i,i<=n -> z i+z (S i)<=r i) by (intros;apply h;lia).
    specialize (ih (conj start earlier)). destruct ih as [left right].
    { split;intros;[apply coins|apply cover];lia. }
    pose proof (h n (Nat.le_succ_diag_r _)).
    pose proof (h (S n) (Nat.le_refl _)). specialize (cover n (Nat.lt_succ_diag_r _)).
    rewrite !amount_step. lia.
Qed.

Theorem ceiling_law : CeilingLaw.
Proof.
  intros n r z c h p. exact (proj1 (cost_bound _ _ _ _ h p)).
Qed.

Lemma sum_same m (u v:View) (h:forall i,i<m -> u i=v i) :
  accMass u m=accMass v m.
Proof.
  induction m as [|m ih];[reflexivity|].
  cbn [accMass]. rewrite ih, h;try reflexivity;try lia. intros;apply h;lia.
Qed.

Lemma extend_price n r c (p:Price n r c) x
    (hx:x=0 \/ x=r (S n)) (e:c n=r n \/ x=r (S n)) :
    exists d,Price (S n) r d /\ Amount (S n) d=Amount n c+x /\ d (S n)=x.
Proof.
  set (d:=fun i=>if i <=? n then c i else x).
  assert (a:forall i,i<=n -> d i=c i).
  { intros i l. unfold d. rewrite (proj2 (Nat.leb_le _ _) l). reflexivity. }
  assert (b:d (S n)=x).
  { unfold d. rewrite (proj2 (Nat.leb_gt _ _) (Nat.lt_succ_diag_r _)). reflexivity. }
  assert (w:Amount n d=Amount n c).
  { apply sum_same. intros i hi. apply a. unfold successor in hi. lia. }
  exists d. split;[|rewrite amount_step,w,b;split;reflexivity].
  unfold Price,allN,implies,leN,ltN,eqN,both,either,zero,successor in *.
  destruct p as [coins cover]. split.
  - intros i hi. destruct (Nat.eq_dec i (S n)) as [->|ne].
    + rewrite b. exact hx.
    + rewrite a by lia. apply coins. lia.
  - intros i hi. rewrite a by lia. destruct (Nat.eq_dec i n) as [->|ne].
    + rewrite b. exact e.
    + rewrite a by lia. apply cover. lia.
Qed.

Lemma priced n r :
    (exists c,Price n r c /\ Amount n c=Limit n r) /\
    (exists c,Price n r c /\ Amount n c+takeEdge r n=Limit n r+r n /\ c n=r n).
Proof.
  induction n as [|i ih].
  - assert (z:forall c:View,c 0=0 \/ c 0=r 0 -> Price 0 r c).
    { intros c h. unfold Price,allN,implies,eqN,leN,ltN,both,either,zero,successor.
      split;intros j hi;[assert (j=0) by lia;subst j;exact h|lia]. }
    split.
    + exists (fun _ => 0). split;[apply z;left|];reflexivity.
    + exists r. split;[apply z;right;reflexivity|].
      unfold Limit. rewrite !amount_zero. change (r 0+0=0+r 0 /\ r 0=r 0). lia.
  - destruct ih as [[c [h v]] [d [g [w j]]]].
    destruct (extend_price _ _ _ h (r (S i)) (or_intror eq_refl) (or_intror eq_refl))
      as [x [a [b e]]].
    destruct (extend_price _ _ _ g 0 (or_introl eq_refl) (or_introl j)) as [y [q [t _]]].
    assert (m:Limit (S i) r=Limit i r+takeEdge r (S i)) by reflexivity.
    pose proof (edge_step r i). pose proof (edge_bound r i).
    split.
    + destruct (le_dec (r i-takeEdge r i) (r (S i))).
      * exists y. split;[exact q|lia].
      * exists x. split;[exact a|lia].
    + exists x. split;[exact a|lia].
Qed.

Theorem cover_law : CoverLaw.
Proof. intros n r. exact (proj1 (priced n r)). Qed.

Theorem clip_law : ClipLaw.
Proof.
  intros n r k.
  assert (clip:forall i,Clipped r k i <= takeEdge r i).
  { intro i. unfold Clipped,subN,least,Amount,successor. cbn [accMass]. lia. }
  split.
  - split.
    + specialize (clip 0). change (Clipped r k 0<=0) in clip. unfold eqN,zero. lia.
    + intros i hi. pose proof (proj2 (greedy_law n r) i hi) as t.
      pose proof (clip i). pose proof (clip (S i)). unfold leN,addN,successor in *. lia.
  - change (Amount n (Clipped r k)=Nat.min k (Amount n (takeEdge r))).
    assert (step:forall i,Clipped r k (S i)=
      Nat.min k (Amount (S i) (takeEdge r))-Nat.min k (Amount i (takeEdge r))) by (intro;reflexivity).
    induction n as [|i ih].
    + rewrite !amount_zero. specialize (clip 0).
      change (Clipped r k 0 <= 0) in clip. change (Clipped r k 0=Nat.min k 0). lia.
    + rewrite amount_step,step,ih,(amount_step (takeEdge r)). lia.
Qed.

Lemma sum_add n (f u v:View) (h:forall i,i<=n -> f i=u i+v i) :
  Amount n f=Amount n u+Amount n v.
Proof.
  induction n as [|n ih].
  - rewrite !amount_zero. apply h. lia.
  - assert (l:forall i,i<=n -> f i=u i+v i) by (intros;apply h;lia).
    specialize (ih l). specialize (h (S n) (Nat.le_refl _)). rewrite !amount_step. lia.
Qed.

Lemma at_most n r z (p:Trade n r z) : Amount n z<=Limit n r.
Proof.
  destruct (cover_law n r) as [c [t h]]. unfold eqN in h. rewrite <- h.
  exact (ceiling_law n r z c p t).
Qed.

Theorem range_law : RangeLaw.
Proof.
  intros n a b k. unfold iffP,both,leN,High,addN. split.
  - intros [f [h e]]. split.
    + apply (proj1 (reports_law _ _ _)). exists f. exact h.
    + destruct (all_law n a b f h) as [legal v].
      pose proof (sum_add n f (Base n a b) (Extra n a b f) v) as bill.
      pose proof (at_most _ _ _ legal). unfold eqN in e. unfold Low. lia.
  - intros [fit [l u]].
    destruct (clip_law n (Room n a b) (k-Low n a b)) as [p t].
    set (z:=Clipped (Room n a b) (k-Low n a b)) in *.
    exists (Lift n a b z). split.
    + apply (proj2 (lift_law _ _ _ _)). exact (conj fit p).
    + assert (sum:Amount n (Lift n a b z)=Low n a b+Amount n z).
      { apply (sum_add n (Lift n a b z) (Base n a b) z). intros. reflexivity. }
      unfold eqN,least in *. lia.
Qed.

Lemma zero_amount n f : Amount n f=0 <-> forall i,i<=n -> f i=0.
Proof.
  induction n as [|n ih].
  - rewrite amount_zero. split.
    + intros q i h. assert (i=0) by lia. subst i. exact q.
    + intro p. apply p. lia.
  - rewrite amount_step. split.
    + intros h i hi. destruct (Nat.eq_dec i (S n)) as [->|ne];[lia|].
      apply (proj1 ih);lia.
    + intro h. pose proof (h (S n) (Nat.le_refl _)).
      assert (v:Amount n f=0) by (apply (proj2 ih);intros;apply h;lia). lia.
Qed.

Theorem gap_law : GapLaw.
Proof.
  intros n r.
  unfold iffP,Limit,Apart,allN,implies,ltN,either,eqN,zero,successor.
  rewrite zero_amount. split.
  - intros h i hi. pose proof (h i (ltac:(lia))) as t.
    specialize (h (S i) hi). rewrite edge_step,t in h. lia.
  - intros h i hi. destruct i as [|i];[reflexivity|].
    specialize (h i hi). rewrite edge_step. lia.
Qed.

Lemma same_counts n a b (p:Fits n a b) (u:UniqueLedger n a b) :
    Low n a b=High n a b.
Proof.
  assert (l: Low n a b<=High n a b) by (unfold High,addN;lia).
  destruct (proj2 (range_law n a b (Low n a b)) (conj p (conj (Nat.le_refl _) l)))
    as [f [[s [t left]] lo]].
  destruct (proj2 (range_law n a b (High n a b)) (conj p (conj l (Nat.le_refl _))))
    as [g [[v [w right]] hi]].
  unfold eqN in lo,hi. rewrite <- lo,<- hi. apply sum_same. intros i h.
  exact (proj2 (proj2 (u s t f v w g left right i (proj1 (Nat.lt_succ_r _ _) h)))).
Qed.

Lemma fixed n a b f (p:Limit n (Room n a b)=0) (h:Flows n a b f)
    i (hi:i<=n) : f i=Base n a b i.
Proof.
  destruct (all_law _ _ _ _ h) as [z w].
  pose proof (at_most _ _ _ z) as cost.
  pose proof (proj1 (zero_amount n (Extra n a b f)) (ltac:(lia)) i hi).
  specialize (w i hi). unfold eqN,Lift,addN in w. lia.
Qed.

Lemma forced n a b (p:Limit n (Room n a b)=0) : UniqueLedger n a b.
Proof.
  intros s t f u v g h k i hi. unfold leN in hi.
  assert (names:forall j,j<=n -> f j=g j).
  { intros j hj. transitivity (Base n a b j).
    - apply (fixed n a b f p);[exists s,t;exact h|exact hj].
    - symmetry. apply (fixed n a b g p);[exists u,v;exact k|exact hj]. }
  pose proof (balance_law _ _ _ _ _ _ i h hi) as l.
  pose proof (balance_law _ _ _ _ _ _ i k hi) as r.
  pose proof (names i hi) as current.
  unfold both,eqN,addN,successor in l,r. unfold both,eqN.
  destruct (Nat.eq_dec i n) as [->|ne].
  - pose proof (proj1 (proj2 h) n (Nat.le_refl _)) as x.
    pose proof (proj1 (proj2 k) n (Nat.le_refl _)) as y.
    unfold eqN,addN,successor in x,y. rewrite pad_end in x,y. lia.
  - specialize (names (S i) (ltac:(lia))). lia.
Qed.

Theorem count_law : CountLaw.
Proof.
  intros n a b h. split;[apply same_counts;assumption|].
  intro t. unfold eqN,High,addN in t. apply forced. lia.
Qed.

Theorem unique_law : UniqueLaw.
Proof.
  intros n a b h.
  pose proof (count_law _ _ _ h) as x.
  pose proof (gap_law n (Room n a b)) as y.
  unfold iffP in x,y |- *. rewrite x,<- y. unfold eqN,High,addN,zero. lia.
Qed.

Theorem plan_law : PlanLaw.
Proof.
  intros n a b k. split.
  - intro p. destruct (proj1 (range_law n a b k) p) as [fit [l h]].
    destruct (clip_law n (Room n a b) (k-Low n a b)) as [q t].
    assert (f:Flows n a b (Plan n a b k)).
    { apply (proj2 (lift_law _ _ _ _)). exact (conj fit q). }
    split;[exact (from_cuts _ _ _ _ (proj1 (cuts_law _ _ _ _) f))|].
    assert (sum:Amount n (Plan n a b k)=Low n a b+Amount n (Clipped (Room n a b) (k-Low n a b))).
    { apply (sum_add n (Plan n a b k) (Base n a b) (Clipped (Room n a b) (k-Low n a b))).
      intros. reflexivity. }
    unfold eqN,least in t. unfold leN,High,addN in h. unfold leN in l. unfold eqN. lia.
  - intros [h w]. exists (Plan n a b k). split;[|exact w].
    exists (Stays n a b (Plan n a b k)),(Singles n a b (Plan n a b k)). exact h.
Qed.

Theorem invoice_law : InvoiceLaw.
Proof.
  intros n r z c t p cost.
  pose proof (at_most _ _ _ t).
  assert (u:Limit n r<=Amount n c) by exact (ceiling_law _ _ _ _ (greedy_law n r) p).
  unfold eqN in cost |- *. lia.
Qed.

Lemma pulse_ok n i k r (a:k<=r i) (b:k<=r (S i)) :
    Trade n r (Pulse i k).
Proof.
  unfold Trade,both,allN,implies,eqN,Pulse,choose,sameN,zero,successor,leN,addN.
  split;[reflexivity|]. intros j hi.
  destruct (j=?S i) eqn:x,(S j=?S i) eqn:y.
  - apply Nat.eqb_eq in x,y. lia.
  - apply Nat.eqb_eq in x. subst j. lia.
  - apply Nat.eqb_eq in y. injection y as e. subst j. lia.
  - lia.
Qed.

Theorem window_law : WindowLaw.
Proof.
  intros n a b i k hi. unfold ltN in hi. split.
  - intros [f [p t]]. destruct (all_law n a b f p) as [u v].
    pose proof (proj2 u i (Nat.lt_le_incl _ _ hi)) as l.
    pose proof (proj2 u (S i) hi) as r. specialize (v (S i) hi).
    split;[apply (proj1 (reports_law _ _ _));exists f;exact p|].
    unfold eqN,successor in t. unfold leN,addN,successor in l,r.
    unfold eqN,Lift,addN in v. unfold both,leN,addN,least,successor. lia.
  - intros [fit [l h]]. unfold leN,addN,least,successor in h,l.
    set (q:=k-Base n a b (S i)).
    assert (ok:Trade n (Room n a b) (Pulse i q)) by (apply pulse_ok;unfold q;lia).
    exists (Lift n a b (Pulse i q)). split.
    + apply (proj2 (lift_law _ _ _ _)). exact (conj fit ok).
    + unfold eqN,Lift,Pulse,addN,choose,sameN,successor,q. rewrite Nat.eqb_refl. lia.
Qed.
