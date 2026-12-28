From Stdlib Require Import Arith Lia Bool List Sorting.Permutation.
Import ListNotations.
Require Import RunNames LineItems BlindTables SecondPeak OneMoreBit CallSheet TwoAtTheTill FiveFaces BeforeTheTrip TheCallback QuietCall FragilePositions.

Definition sameHistory (v w:History) := Permutation.Permutation v w.
Definition measure (s:Row) (v:History) := count_occ (list_eq_dec Nat.eq_dec) v s.
Definition insertRow (s:Row) (v:History) := s::v.
Definition applyCost (v:History) (f:Row->nat) := mass (map f v).
Definition schedule : History := [[];[1];[2];[4];[1;2];[1;7];[2;7]].
Definition requested (j:nat) := atRow schedule j.
Definition allowed (s:Row) := if in_dec (list_eq_dec Nat.eq_dec) s schedule then true else false.
Definition counts : Row := [4;4;4;4;3;4;6].
Definition spareA : Bits := [false;false;false;false;false;true;true;false].
Definition spareH : Bits := [true;true;true;true;true;false;false;true].
Definition groupABE : Row := [0;1;4].
Definition groupDGH : Row := [3;6;7].
Definition twentyFive : nat := 25.
Definition thirteen : nat := 13.
Definition thirtyEight : nat := 38.
Definition twentyFourN : nat := 24.
Definition twelveN : nat := 12.
Definition indicesFromOne (n:nat) := skipn 1 (indices n).

Definition Ticket : Desk -> nat -> nat -> Row :=
fun f i e => f (Delivered i e)
.

Definition PlainLog : Desk -> nat -> History :=
fun f i => mapHist (Ticket f i) Errors
.

Definition Journal : Desk -> nat -> History :=
fun f i => insertRow (Ticket f i zero) (PlainLog f i)
.

Definition Unlinked : Desk -> Prop :=
fun f => Hides f (Extra zero)
.

Definition FairLog : Desk -> Prop :=
fun f => allN (fun i => implies (ltN i eight) (sameHistory (Journal f i) (Journal f zero)))
.

Definition ReachLevel : nat -> Row -> nat :=
fun k s => choose (lessB k (total s)) one zero
.

Definition OrdinaryUses : Desk -> nat -> nat -> nat :=
fun f i k => applyCost (PlainLog f i) (ReachLevel k)
.

Definition WeightedUses : Desk -> nat -> nat -> nat :=
fun f i k => applyCost (Journal f i) (ReachLevel k)
.

Definition OtherUses : Desk -> nat -> nat -> nat :=
fun f i k => applyCost (mapHist (Ticket f i) (indicesFromOne twentyEight)) (ReachLevel k)
.

Definition ThresholdSum : Desk -> nat -> nat :=
fun f i => addN (OrdinaryUses f i zero) (OrdinaryUses f i one)
.

Definition Extreme : nat -> Prop :=
fun i => either (eqN i zero) (eqN i seven)
.

Definition FloorAt : nat -> nat :=
fun i => choose (orB (sameN i zero) (sameN i seven)) thirtyEight thirtySix
.

Definition Protects : Desk -> Prop :=
fun f => both (Honors f) (Unlinked f)
.

Definition Under : Desk -> nat -> Prop :=
fun f m => allN (fun i => implies (ltN i eight) (leN (Bill f i) m))
.

Definition Feasible : nat -> Prop :=
fun m => someDesk (fun f => both (Protects f) (Under f m))
.

Definition AverageAtMost : Desk -> nat -> Prop :=
fun f m => allN (fun i => implies (ltN i eight) (leN (WeightedBill f (Extra zero) i) m))
.

Definition WeightedFeasible : nat -> Prop :=
fun m => someDesk (fun f => both (Protects f) (AverageAtMost f m))
.

Definition Exception : Bits -> bool :=
fun z => orB (sameWord z spareA) (sameWord z spareH)
.

Definition Prefer : Row -> bool :=
fun u => orB (sameRequest u groupABE) (sameRequest u groupDGH)
.

Definition ThreeWay : Row -> nat :=
fun u => choose (Prefer u) five
   (choose (Separates u (askTwo two seven)) six
    (choose (Separates u (askTwo one seven)) five four))
.

Definition Code : Bits -> nat :=
fun z => choose (lessB (total (Origins z)) two) (choose (Exception z) six zero)
   (choose (sameN (total (Origins z)) two) (OneCode (Origins z)) (ThreeWay (Origins z)))
.

Definition AnswerDesk : Desk :=
fun z => requested (Code z)
.

Definition Accepted : nat -> nat -> bool :=
fun i e => andB (Verified (Delivered i e) (Ticket AnswerDesk i e))
  (allowed (Ticket AnswerDesk i e))
.

Definition Histogram : nat -> Row :=
fun i => mapN (fun j => measure (requested j) (Journal AnswerDesk i)) (indices seven)
.

Definition EachCost : nat -> bool :=
fun i => andB (sameN (Bill AnswerDesk i) (FloorAt i))
    (sameN (WeightedBill AnswerDesk (Extra zero) i) thirtyEight)
.

Definition Audit : nat -> bool :=
fun i => andB (belowAll twentyEight (Accepted i))
   (andB (sameRequest (Histogram i) counts) (EachCost i))
.

Definition Better : Desk -> Desk -> Prop :=
fun f g => allN (fun i => implies (ltN i eight)
    (both (leN (Bill f i) (Bill g i))
     (leN (WeightedBill f (Extra zero) i) (WeightedBill g (Extra zero) i))))
.

Definition ReceiptLaw : Prop :=
everyDesk (fun f => allN (fun i => allRows (fun s =>
  eqN (measure s (Journal f i)) (WeightOf twentyEight (Extra zero) (Visible f i s)))))
.

Definition HistogramLaw : Prop :=
everyDesk (fun f =>
  iffP (Unlinked f) (FairLog f))
.

Definition ChargeLaw : Prop :=
everyDesk (fun f => allN (fun i =>
  eqN (applyCost (Journal f i) total) (WeightedBill f (Extra zero) i)))
.

Definition ThresholdLaw : Prop :=
everyDesk (fun f => allN (fun i => allN (fun k =>
  implies (Unlinked f) (implies (ltN i eight) (eqN (WeightedUses f i k) (WeightedUses f one k))))))
.

Definition LevelsLaw : Prop :=
everyDesk (fun f => allN (fun i =>
  leN (ThresholdSum f i) (Bill f i)))
.

Definition BenchmarkLaw : Prop :=
both (eqN (WeightedUses LocalCall one zero) twentyFive)
    (eqN (WeightedUses LocalCall one one) thirteen)
.

Definition EndpointLaw : Prop :=
allN (fun i =>
  implies (Extreme i) (both (eqN (OtherUses LocalCall i zero) twentyFourN)
   (eqN (OtherUses LocalCall i one) twelveN)))
.

Definition SourceLaw : Prop :=
everyDesk (fun f => allN (fun i =>
  implies (Protects f) (implies (Extreme i)
    (both (leN twentyFive (OrdinaryUses f i zero)) (leN thirteen (OrdinaryUses f i one))))))
.

Definition LowerLaw : Prop :=
everyDesk (fun f => allN (fun i =>
  implies (Protects f) (implies (ltN i eight) (leN (FloorAt i) (Bill f i)))))
.

Definition WeightedLowerLaw : Prop :=
everyDesk (fun f => allN (fun i =>
  implies (Protects f) (implies (ltN i eight) (leN thirtyEight (WeightedBill f (Extra zero) i)))))
.

Definition AuditLaw : Prop :=
eqB (belowAll eight Audit) lit
.

Definition ValidLaw : Prop :=
Honors AnswerDesk
.

Definition CountsLaw : Prop :=
allN (fun i =>
  implies (ltN i eight) (equalRequest (Histogram i) counts))
.

Definition PrivacyLaw : Prop :=
Unlinked AnswerDesk
.

Definition AchieveLaw : Prop :=
allN (fun i =>
  implies (ltN i eight) (both (eqN (Bill AnswerDesk i) (FloorAt i))
   (eqN (WeightedBill AnswerDesk (Extra zero) i) thirtyEight)))
.

Definition OptimumLaw : Prop :=
everyDesk (fun f =>
  implies (Protects f) (Better AnswerDesk f))
.

Definition WorstLaw : Prop :=
allN (fun n =>
  iffP (Feasible n) (leN thirtyEight n))
.

Definition MeanLaw : Prop :=
allN (fun n =>
  iffP (WeightedFeasible n) (leN thirtyEight n))
.

Definition AnswerLaw : Prop :=
both (Protects AnswerDesk) (both (Under AnswerDesk thirtyEight)
   (both (AverageAtMost AnswerDesk thirtyEight) (both (deny (Feasible thirtySeven))
      (deny (WeightedFeasible thirtySeven)))))
.



Lemma first_aux u (t:forall e,In e u -> e<>0) (p:nat->Row) (s:Row) :
    measure s (map p u)=SumOver u (fun e=>choose (sameRequest (p e) s) (Extra 0 e) zero).
Proof.
  unfold measure,SumOver,mapN. induction u as [|e u ih];[reflexivity|].
  assert (a:e<>0) by (apply t;left;reflexivity).
  assert (b:forall i,In i u -> i<>0) by (intros i h;apply t;right;exact h).
  specialize (ih b).
  assert (g:Extra 0 e=1).
  { unfold Extra,choose,sameN. rewrite (proj2 (Nat.eqb_neq _ _) a);reflexivity. }
  cbn [map count_occ mass]. rewrite g,ih.
  unfold sameRequest,choose,zero. destruct (list_eq_dec _ _ _);lia.
Qed.

Lemma tail_ok : forall e,In e (indicesFromOne 28) -> e<>0.
Proof. intros e t. change (In e (seq 1 27)) in t. apply in_seq in t. lia. Qed.

Lemma extra_count u (no:forall e,In e u -> e<>0) (p:nat->Row) s :
    measure s (p 0::p 0::map p u)=
      SumOver (0::u) (fun e=>choose (sameRequest (p e) s) (Extra 0 e) zero).
Proof.
  pose (v:=fun e=>choose (sameRequest (p e) s) (Extra 0 e) zero).
  change (measure s (p 0::p 0::map p u)=v 0+SumOver u v).
  assert (a:measure s (map p u)=SumOver u v) by exact (first_aux u no p s).
  unfold measure in *. cbn [count_occ]. rewrite a.
  assert (b:v 0=(if list_eq_dec Nat.eq_dec (p 0) s then 2 else 0)).
  { unfold v,sameRequest,choose. destruct (list_eq_dec _ _ _);reflexivity. }
  rewrite b. destruct (list_eq_dec _ _ _);lia.
Qed.

Theorem receipt_law : ReceiptLaw.
Proof. intros f i s. exact (extra_count _ tail_ok (Ticket f i) s). Qed.

Theorem histogram_law : HistogramLaw.
Proof.
  intro f;split.
  - intros h i hi. apply (proj2 (Permutation_count_occ (list_eq_dec Nat.eq_dec) _ _)).
    intro s. exact (eq_trans (receipt_law f i s)
      (eq_trans (h i hi s) (eq_sym (receipt_law f 0 s)))).
  - intros h i hi s.
    pose proof (proj1 (Permutation_count_occ (list_eq_dec Nat.eq_dec) _ _) (h i hi) s) as c.
    exact (eq_trans (eq_sym (receipt_law f i s)) (eq_trans c (receipt_law f 0 s))).
Qed.

Lemma append_cost r (p:nat->Row) s :
    applyCost (map p r) s=SumOver r (fun j=>s (p j)).
Proof. unfold applyCost,SumOver,mapN. rewrite map_map. reflexivity. Qed.

Lemma weight_one r (u:forall e,In e r -> e<>0) f i :
    SumOver r (fun e=>Extra 0 e*CountAt f i e)=SumOver r (CountAt f i).
Proof.
  apply sum_same. intros e t. unfold Extra,choose,sameN.
  rewrite (proj2 (Nat.eqb_neq _ _) (u _ t)). apply Nat.mul_1_l.
Qed.

Lemma charge_tail u (p:forall e,In e u -> e<>0) f i :
  applyCost (Ticket f i 0 :: map (Ticket f i) (0::u)) total =
    SumOver (0::u) (fun e=>Extra 0 e*CountAt f i e).
Proof.
  pose (x:=CountAt f i 0).
  change (x+(x+applyCost (map (Ticket f i) u) total)=2*x+
    SumOver u (fun e=>Extra 0 e*CountAt f i e)).
  rewrite (weight_one u p),append_cost.
  change (x+(x+SumOver u (CountAt f i))=2*x+SumOver u (CountAt f i)). lia.
Qed.

Theorem charge_law : ChargeLaw.
Proof. intros f i. exact (charge_tail _ tail_ok f i). Qed.

Lemma paid_perm b v w (h:Permutation.Permutation v w) :
    applyCost v b=applyCost w b.
Proof.
  unfold applyCost. induction h;cbn [map mass];lia.
Qed.

Theorem threshold_law : ThresholdLaw.
Proof.
  intros f i k p hi. pose proof (proj1 (histogram_law f) p) as g.
  exact (paid_perm (ReachLevel k) _ _
    (Permutation_trans (g i hi) (Permutation_sym (g 1 ltac:(change (1<8);lia))))).
Qed.

Lemma two_counts s : ReachLevel 0 s + ReachLevel 1 s <= length s.
Proof.
  unfold ReachLevel,choose,lessB,total,one,zero.
  destruct (0<?length s) eqn:e, (1<?length s) eqn:t;
  (apply Nat.ltb_lt in e || apply Nat.ltb_ge in e);
  (apply Nat.ltb_lt in t || apply Nat.ltb_ge in t);lia.
Qed.

Lemma count_mono k s u (h:length s<=length u) : ReachLevel k s<=ReachLevel k u.
Proof.
  unfold ReachLevel,choose,lessB,total,one,zero.
  destruct (k<?length s) eqn:e,(k<?length u) eqn:t;
  (apply Nat.ltb_lt in e || apply Nat.ltb_ge in e);
  (apply Nat.ltb_lt in t || apply Nat.ltb_ge in t);lia.
Qed.

Lemma tally_bound r f i :
    applyCost (map (Ticket f i) r) (ReachLevel 0)+
    applyCost (map (Ticket f i) r) (ReachLevel 1)<=SumOver r (CountAt f i).
Proof.
  induction r as [|e r ih];[apply Nat.le_refl|].
  pose proof (two_counts (Ticket f i e)) as b.
  change (ReachLevel 0 (Ticket f i e)+ReachLevel 1 (Ticket f i e)<=CountAt f i e) in b.
  change (ReachLevel 0 (Ticket f i e)+applyCost (map (Ticket f i) r) (ReachLevel 0)+
      (ReachLevel 1 (Ticket f i e)+applyCost (map (Ticket f i) r) (ReachLevel 1))
      <= CountAt f i e+SumOver r (CountAt f i)).
  lia.
Qed.

Theorem levels_law : LevelsLaw.
Proof. intros f i;exact (tally_bound Errors f i). Qed.

Theorem benchmark_law : BenchmarkLaw.
Proof. vm_compute;split;reflexivity. Qed.

Theorem endpoint_law : EndpointLaw.
Proof. intros i [->| ->];vm_compute;split;reflexivity. Qed.

Lemma monotone r (sub:forall e,In e r -> e<28) f (h:Honors f) i (b:i<8) k :
  applyCost (map (Ticket LocalCall i) r) (ReachLevel k)<=
  applyCost (map (Ticket f i) r) (ReachLevel k).
Proof.
  induction r as [|e r ih];[apply Nat.le_refl|].
  apply Nat.add_le_mono.
  - exact (count_mono k (Ticket LocalCall i e) (Ticket f i e)
      (local_floor_law f i e h b (sub e (or_introl eq_refl)))).
  - apply ih. intros j u. apply sub;right;exact u.
Qed.

Lemma sample_floor f i k (s:Protects f) (a:i<8) :
    WeightedUses LocalCall 1 k<=WeightedUses f i k.
Proof.
  assert (g:WeightedUses f i k=WeightedUses f 1 k) by exact (threshold_law _ _ _ (proj2 s) a).
  rewrite g. refine (monotone (0::Errors) _ _ (proj1 s) 1 ltac:(lia) k).
  intros e [<-|v];[lia|exact (edge_bound _ v)].
Qed.

Lemma lift_bound r o n (x:n<=r) (y:n+1<=o+(o+r)) : n+1<=o+r.
Proof. lia. Qed.

Lemma increase f i k n (s:Protects f) (a:i<8)
    (b:OtherUses LocalCall i k=n) (c:WeightedUses LocalCall 1 k=n+1) :
    n+1<=OrdinaryUses f i k.
Proof.
  assert (m:OtherUses LocalCall i k<=OtherUses f i k).
  { refine (monotone (indicesFromOne 28) _ _ (proj1 s) i a k).
    intros j v. change (In j (seq 1 27)) in v. apply in_seq in v;lia. }
  pose proof (sample_floor f i k s a) as u.
  rewrite b in m. rewrite c in u.
  exact (lift_bound _ (ReachLevel k (Ticket f i 0)) n m u).
Qed.

Theorem source_law : SourceLaw.
Proof.
  intros f i s g.
  assert (v:i<8) by (destruct g as [e|e];unfold eqN,zero,seven in e;lia).
  split.
  - exact (increase f i 0 24 s v (proj1 (endpoint_law i g)) (proj1 benchmark_law)).
  - exact (increase f i 1 12 s v (proj2 (endpoint_law i g)) (proj2 benchmark_law)).
Qed.

Theorem lower_law : LowerLaw.
Proof.
  intros f i s a. unfold FloorAt,choose,orB,sameN.
  destruct ((i=?zero)||(i=?seven)) eqn:e.
  - rewrite orb_true_iff,!Nat.eqb_eq in e.
    destruct (source_law f i s e) as [p q].
    exact (Nat.le_trans _ _ _ (Nat.add_le_mono _ _ _ _ p q) (levels_law _ _)).
  - exact (proj2 (proj2 thirty_six_law) _ _ (proj1 s) a).
Qed.

Theorem weighted_lower_law : WeightedLowerLaw.
Proof.
  intros f i s a.
  pose proof (Nat.add_le_mono _ _ _ _ (sample_floor f i 0 s a) (sample_floor f i 1 s a)) as b.
  assert (d:WeightedUses f i 0+WeightedUses f i 1<=applyCost (Journal f i) total).
  { assert (v:applyCost (Journal f i) total=SumOver (0::Errors) (CountAt f i)) by
      exact (append_cost (0::Errors) (Ticket f i) total).
    rewrite v. exact (tally_bound (0::Errors) f i). }
  pose proof (proj1 benchmark_law) as x. pose proof (proj2 benchmark_law) as y.
  change (WeightedUses LocalCall 1 0=25) in x. change (WeightedUses LocalCall 1 1=13) in y.
  rewrite x,y in b.
  assert (e:applyCost (Journal f i) total=WeightedBill f (Extra 0) i) by exact (charge_law _ _).
  rewrite e in d. exact (Nat.le_trans _ _ _ b d).
Qed.

Theorem audit_law : AuditLaw.
Proof. vm_compute. reflexivity. Qed.

Lemma result i (hi:i<8) :
    belowAll 28 (Accepted i)=true /\ Histogram i=counts /\ Bill AnswerDesk i=FloorAt i /\
    WeightedBill AnswerDesk (Extra 0) i=38.
Proof.
  pose proof (FragilePositions.first_aux 8 Audit audit_law i hi) as t.
  unfold Audit,EachCost,andB,sameN in t.
  rewrite !andb_true_iff,!Nat.eqb_eq in t. destruct t as [a [b c]].
  split;[exact a|]. split;[unfold sameRequest in b;destruct (list_eq_dec _ _ _);[assumption|discriminate]|exact c].
Qed.

Lemma event i e (hi:i<8) (he:e<28) :
    Verified (Delivered i e) (Ticket AnswerDesk i e)=true /\ allowed (Ticket AnswerDesk i e)=true.
Proof.
  apply andb_true_iff. exact (FragilePositions.first_aux _ _ (proj1 (result _ hi)) _ he).
Qed.

Theorem valid_law : ValidLaw.
Proof.
  intros i e hi he. pose proof (proj1 (event i e hi he)) as h.
  apply andb_true_iff in h. split.
  - intros j mem. pose proof (proj1 (forallb_forall _ _) (proj1 h) _ mem) as u.
    rewrite andb_true_iff,!Nat.leb_le in u. exact u.
  - exact (proj1 (decision_law _ _) (proj2 h)).
Qed.

Theorem counts_law : CountsLaw.
Proof. intros i b. exact (proj1 (proj2 (result _ b))). Qed.

Lemma menu s (h:In s schedule) : exists j,j<7 /\ requested j=s.
Proof.
  assert (e:schedule=map requested (indices 7)) by reflexivity.
  rewrite e in h. apply in_map_iff in h. destruct h as [j [g p]].
  apply in_seq in p. exists j. split;[lia|exact g].
Qed.

Lemma allowed_in (s:Row) (p:allowed s=true) : In s schedule.
Proof. unfold allowed in p. destruct (in_dec _ _ _);[assumption|discriminate]. Qed.

Lemma appears i (hi:i<8) s (mem:In s (Journal AnswerDesk i)) : In s schedule.
Proof.
  destruct mem as [<-|a].
  - exact (allowed_in _ (proj2 (event i 0 hi ltac:(lia)))).
  - apply in_map_iff in a. destruct a as [e [<- p]].
    exact (allowed_in _ (proj2 (event i e hi (edge_bound _ p)))).
Qed.

Lemma lookup_aux (f:nat->nat) j (b:j<7) : f j=label (map f (seq 0 7)) j.
Proof.
  unfold label. rewrite (nth_indep _ 0 (f 0)) by (rewrite length_map,length_seq;lia).
  rewrite map_nth,seq_nth by lia. reflexivity.
Qed.

Lemma lookup i j (hi:i<8) (hj:j<7) :
    measure (requested j) (Journal AnswerDesk i)=label counts j.
Proof.
  pose proof (counts_law _ hi) as h. unfold equalRequest in h.
  rewrite <-h. exact (lookup_aux (fun k=>measure (requested k) (Journal AnswerDesk i)) j hj).
Qed.

Lemma absent (v:History) s (h:~In s v) : measure s v=0.
Proof.
  unfold measure. destruct (count_occ (list_eq_dec Nat.eq_dec) v s) eqn:e;[reflexivity|].
  exfalso. apply h. apply (proj2 (count_occ_In (list_eq_dec Nat.eq_dec) v s));lia.
Qed.

Theorem privacy_law : PrivacyLaw.
Proof.
  apply (proj2 (histogram_law _)).
  intros i hi. apply (proj2 (Permutation_count_occ (list_eq_dec Nat.eq_dec) _ _)).
  intro s. destruct (in_dec (list_eq_dec Nat.eq_dec) s schedule) as [m|m].
  - destruct (menu _ m) as [j [b <-]].
    exact (eq_trans (lookup _ j hi b) (eq_sym (lookup 0 j ltac:(lia) b))).
  - exact (eq_trans (absent _ _ (fun t=>m (appears _ hi _ t)))
      (eq_sym (absent _ _ (fun t=>m (appears 0 ltac:(lia) _ t))))).
Qed.

Theorem achieve_law : AchieveLaw.
Proof. intros i hi. exact (proj2 (proj2 (result _ hi))). Qed.

Theorem optimum_law : OptimumLaw.
Proof.
  intros f h i b. destruct (achieve_law i b) as [a e]. unfold eqN in a,e.
  rewrite a,e. split;[exact (lower_law f i h b)|exact (weighted_lower_law f i h b)].
Qed.

Lemma ceiling : Under AnswerDesk 38.
Proof.
  intros i a. pose proof (proj1 (achieve_law _ a)) as t.
  unfold leN,eqN in *. rewrite t. unfold FloorAt,choose,thirtySix,thirtyEight. destruct (orB _ _);lia.
Qed.

Lemma weighted_ceiling : AverageAtMost AnswerDesk 38.
Proof.
  intros i a. pose proof (proj2 (achieve_law _ a)) as t. unfold leN,eqN in *.
  rewrite t;apply Nat.le_refl.
Qed.

Theorem worst_law : WorstLaw.
Proof.
  intro n;split.
  - intros [f [h b]]. exact (Nat.le_trans _ _ _ (lower_law f 0 h ltac:(change (0<8);lia))
      (b 0 ltac:(change (0<8);lia))).
  - intro h. exists AnswerDesk. split;[exact (conj valid_law privacy_law)|].
    intros i a. exact (Nat.le_trans _ _ _ (ceiling i a) h).
Qed.

Theorem mean_law : MeanLaw.
Proof.
  intro n;split.
  - intros [f [h b]]. exact (Nat.le_trans _ _ _ (weighted_lower_law f 0 h ltac:(change (0<8);lia))
      (b 0 ltac:(change (0<8);lia))).
  - intro h. exists AnswerDesk. split;[exact (conj valid_law privacy_law)|].
    intros i a. exact (Nat.le_trans _ _ _ (weighted_ceiling i a) h).
Qed.

Theorem answer_law : AnswerLaw.
Proof.
  split;[exact (conj valid_law privacy_law)|]. split;[exact ceiling|].
  split;[exact weighted_ceiling|]. split.
  - intro h. pose proof (proj1 (worst_law _) h) as g. change (38<=37) in g;lia.
  - intro h. pose proof (proj1 (mean_law _) h) as g. change (38<=37) in g;lia.
Qed.
