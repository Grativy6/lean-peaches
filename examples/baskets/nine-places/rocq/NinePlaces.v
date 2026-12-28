From Stdlib Require Import Arith Lia Bool List Sorting.Permutation.
Import ListNotations.
Require Import RunNames LineItems BlindTables SecondPeak OneMoreBit CallSheet TwoAtTheTill FiveFaces BeforeTheTrip TheCallback QuietCall FragilePositions ThirtyEight.

Definition rest : Row := skipn 4 (indices 28).
Definition bridges : History := [[9;0];[9;0];[9;0];[9;0];[4;6];[2;6];[2;5];[3;5];[6;10];[1;11];[6;8];[1;9];[4;14];[1;14];[1;13];[3;13];[5;18];[2;19];[5;16];[2;17];[4;22];[3;23];[4;20];[3;21];[5;26];[1;26];[1;25];[2;25]].
Definition forty : nat := 40.
Definition lateCounts : Row := [3;4;4;4;3;4;7].
Definition lateIndex : Row := [0;4;12;24;24;12;4;0].
Definition onWhich (p:bool) (a b:Row) := if p then a else b.

Definition Capped : Desk -> Prop :=
fun f => both (Protects f) (Under f thirtyEight)
.

Definition Joint : Desk -> Prop :=
fun f => both (Capped f) (AverageAtMost f thirtyEight)
.

Definition Inside : nat -> Prop :=
fun i => both (ltN zero i) (ltN i seven)
.

Definition UnitSlot : nat -> Prop :=
fun a => both (ltN zero a) (ltN a four)
.

Definition TwoMore : nat -> nat -> nat -> nat -> bool :=
fun a b i e => orB (andB (sameN i zero) (sameN e a))
  (andB (sameN i seven) (sameN e b))
.

Definition PatternCost : nat -> nat -> nat -> nat -> nat :=
fun a b i e => choose (TwoMore a b i e) two (CountAt LocalCall i e)
.

Definition Placed : Desk -> nat -> nat -> Prop :=
fun f a b => allN (fun i => allN (fun e => implies (ltN i eight) (implies (ltN e twentyEight)
    (eqN (CountAt f i e) (PatternCost a b i e)))))
.

Definition AmongNine : Desk -> Prop :=
fun f => someN (fun a => someN (fun b => both (UnitSlot a) (both (UnitSlot b) (Placed f a b))))
.

Definition SameLength : Desk -> Desk -> Prop :=
fun f g => allN (fun i => allN (fun e => implies (ltN i eight) (implies (ltN e twentyEight)
   (eqN (CountAt f i e) (CountAt g i e)))))
.

Definition SecondUse : Desk -> nat -> nat -> nat :=
fun f i e => ReachLevel one (Ticket f i e)
.

Definition TailPrice : Desk -> nat -> nat :=
fun f i => SumOver rest (CountAt f i)
.

Definition TailSecond : Desk -> nat -> nat :=
fun f i => SumOver rest (SecondUse f i)
.

Definition Peer : nat -> nat :=
fun e => label (atRow bridges e) zero
.

Definition PeerEvent : nat -> nat :=
fun e => label (atRow bridges e) one
.

Definition Bridge : nat -> bool :=
fun e => andB (andB (lessB zero (Peer e)) (lessB (Peer e) seven))
    (andB (lessB (PeerEvent e) twentyEight)
      (andB (sameWord (Delivered zero e) (Delivered (Peer e) (PeerEvent e)))
        (sameWord (Delivered seven e) (Delivered (Opp (Peer e)) (PeerEvent e)))))
.

Definition MiddleData : nat -> bool :=
fun i => andB (sameN (CountAt LocalCall i zero) two)
  (sameN (WeightedUses LocalCall i one) thirteen)
.

Definition DoubleAll : Desk -> Prop :=
fun f => allN (fun i => implies (ltN i eight) (both (eqN (Bill f i) thirtyEight)
   (both (eqN (CountAt f i zero) two) (eqN (WeightedBill f (Extra zero) i) forty))))
.

Definition Switch : nat -> Desk :=
fun t z => chooseRow (sameN (total (Origins z)) one)
  (chooseRow (andB (lessB t twentyEight) (sameWord z (Delivered (label (Origins z) zero) t)))
    (askTwo two seven) noneR)
  (AnswerDesk z)
.

Definition AtDesk : View -> Desk :=
fun w z => Switch (w (label (Origins z) zero)) z
.

Definition Resolve : nat -> nat -> View :=
fun a b i => choose (sameN i zero) a (choose (sameN i seven) b twentyEight)
.

Definition Nine : nat -> nat -> Desk :=
fun a b => AtDesk (Resolve a b)
.

Definition HighSlot : View :=
fun i => label lateIndex i
.

Definition LargeDesk : Desk :=
AtDesk HighSlot
.

Definition Target : nat -> nat -> nat -> nat :=
fun i t e => choose (sameN e t) two (CountAt LocalCall i e)
.

Definition PerCase : Desk -> nat -> nat -> nat -> bool :=
fun f i t e => andB (Verified (Delivered i e) (Ticket f i e))
  (andB (allowed (Ticket f i e)) (sameN (CountAt f i e) (Target i t e)))
.

Definition Totals : Desk -> nat -> Row :=
fun f i => mapN (fun j => measure (requested j) (Journal f i)) (indices seven)
.

Definition TableOK : Desk -> nat -> nat -> bool -> bool :=
fun f i t p => andB (belowAll twentyEight (PerCase f i t))
  (andB (sameRequest (Totals f i) (onWhich p lateCounts counts))
   (andB (sameN (Bill f i) (choose p thirtyEight (FloorAt i)))
     (sameN (WeightedBill f (Extra zero) i) (choose p forty thirtyEight))))
.

Definition RunBook : View -> bool -> Prop :=
fun w p => allN (fun i => implies (ltN i eight)
    (eqB (TableOK (AtDesk w) i (w i) p) lit))
.

Definition ShortList : nat -> bool :=
fun i => applyB (orB (sameN i zero) (sameN i seven))
    (each (indicesFromOne four) (fun t => TableOK (Switch t) i t off))
    (TableOK (Switch twentyEight) i twentyEight off)
.

Definition LongList : nat -> bool :=
fun i => TableOK (Switch (HighSlot i)) i (HighSlot i) lit
.

Definition EndsOnly : Desk -> Prop :=
fun f => allN (fun i => implies (Inside i) (eqN (Bill f i) thirtySix))
.

Definition Grid : History :=
uniteAll (indicesFromOne four)
  (fun a => mapHist (askTwo a) (indicesFromOne four))
.

Definition LogLaw : Prop :=
everyDesk (fun f => allN (fun i =>
  eqN (WeightedBill f (Extra zero) i) (addN (CountAt f i zero) (Bill f i))))
.

Definition SameWeightLaw : Prop :=
everyDesk (fun f => allN (fun i =>
  implies (Protects f) (implies (ltN i eight)
  (eqN (WeightedBill f (Extra zero) i) (WeightedBill f (Extra zero) zero)))))
.

Definition EndBillLaw : Prop :=
everyDesk (fun f => allN (fun i =>
  implies (Capped f) (implies (Extreme i) (both (eqN (Bill f i) thirtyEight)
  (both (eqN (OrdinaryUses f i zero) twentyFive) (eqN (OrdinaryUses f i one) thirteen))))))
.

Definition MiddleDataLaw : Prop :=
eqB (each (indicesFromOne seven) MiddleData) lit
.

Definition BridgeLaw : Prop :=
eqB (each rest Bridge) lit
.

Definition BaseLaw : Prop :=
allN (fun i =>
  implies (Extreme i) (both (eqN (TailPrice LocalCall i) thirtySix)
    (both (eqN (TailSecond LocalCall i) twelveN)
          (eqB (belowAll four (fun e => sameN (CountAt LocalCall i e) zero)) lit))))
.

Definition TailFloorLaw : Prop :=
everyDesk (fun f => allN (fun i =>
  implies (Capped f) (implies (Extreme i) (leN thirtySix (TailPrice f i)))))
.

Definition NoOneLaw : Prop :=
everyDesk (fun f =>
  implies (Capped f) (neN (CountAt f zero zero) one))
.

Definition DichotomyLaw : Prop :=
everyDesk (fun f =>
  implies (Capped f) (either (Joint f) (DoubleAll f)))
.

Definition InsideLaw : Prop :=
everyDesk (fun f => allN (fun i => allN (fun e =>
  implies (Joint f) (implies (Inside i) (implies (ltN e twentyEight)
   (eqN (CountAt f i e) (CountAt LocalCall i e)))))))
.

Definition NecessityLaw : Prop :=
everyDesk (fun f =>
  implies (Joint f) (AmongNine f))
.

Definition CriterionLaw : Prop :=
everyDesk (fun f =>
  implies (Capped f) (iffP (AmongNine f) (AverageAtMost f thirtyEight)))
.

Definition IffLaw : Prop :=
everyDesk (fun f =>
  implies (Capped f) (iffP (AmongNine f) (eqN (CountAt f zero zero) zero)))
.

Definition SeparatingLaw : Prop :=
everyDesk (fun f => everyDesk (fun g => allN (fun a => allN (fun b => allN (fun j => allN (fun k =>
  implies (UnitSlot a) (implies (UnitSlot b) (implies (UnitSlot j) (implies (UnitSlot k)
   (implies (Placed f a b) (implies (Placed g j k)
   (iffP (SameLength f g) (both (eqN a j) (eqN b k))))))))))))))
.

Definition FreeLaw : Prop :=
everyDesk (fun f =>
  implies (Capped f) (iffP (deny (AmongNine f)) (DoubleAll f)))
.

Definition AccessLaw : Prop :=
allMap (fun w => allN (fun i => allN (fun e =>
  implies (ltN i eight) (implies (ltN e twentyEight)
   (equalRequest (Ticket (AtDesk w) i e) (Ticket (Switch (w i)) i e))))))
.

Definition PanelsLaw : Prop :=
both (eqB (belowAll eight ShortList) lit) (eqB (belowAll eight LongList) lit)
.

Definition MenuLaw : Prop :=
allN (fun a => allN (fun b =>
  implies (UnitSlot a) (implies (UnitSlot b) (RunBook (Resolve a b) off))))
.

Definition ExtraLaw : Prop :=
RunBook HighSlot lit
.

Definition RecoveryLaw : Prop :=
allMap (fun w => allB (fun p =>
  implies (RunBook w p) (Protects (AtDesk w))))
.

Definition AttainLaw : Prop :=
allN (fun a => allN (fun b =>
  implies (UnitSlot a) (implies (UnitSlot b)
  (both (Joint (Nine a b)) (Placed (Nine a b) a b)))))
.

Definition TenthLaw : Prop :=
both (Capped LargeDesk) (both (DoubleAll LargeDesk) (deny (AmongNine LargeDesk)))
.

Definition UniquenessLaw : Prop :=
everyDesk (fun f =>
  implies (Joint f) (someN (fun a => someN (fun b => both (UnitSlot a) (both (UnitSlot b)
   (both (SameLength f (Nine a b)) (allN (fun j => allN (fun k =>
     implies (UnitSlot j) (implies (UnitSlot k) (implies (SameLength f (Nine j k))
        (both (eqN a j) (eqN b k)))))))))))))
.

Definition GridLaw : Prop :=
both (eqN (sizeOfMap Grid) nine) (allN (fun a =>
   iffP (has a (indicesFromOne four)) (UnitSlot a)))
.

Definition OnlyEndsLaw : Prop :=
everyDesk (fun f =>
  implies (Capped f) (iffP (EndsOnly f) (AmongNine f)))
.

Definition SaturationLaw : Prop :=
everyDesk (fun f => allN (fun i =>
  implies (Capped f) (implies (DoubleAll f) (implies (ltN i eight)
   (both (eqN (OrdinaryUses f i zero) twentyFive) (eqN (OrdinaryUses f i one) thirteen))))))
.

Definition ExampleLaw : Prop :=
both (eqN (CountAt LargeDesk zero zero) two)
  (both (eqN (Bill LargeDesk one) thirtyEight) (eqN (WeightedBill LargeDesk (Extra zero) one) forty))
.



Lemma first_aux i (t:Extreme i) : i<8.
Proof. destruct t as [e|e];unfold eqN,zero,seven in e;lia. Qed.

Lemma uses f i k :
    WeightedUses f i k=ReachLevel k (Ticket f i 0)+OrdinaryUses f i k.
Proof. reflexivity. Qed.

Lemma cost_part f i :
    Bill f i=CountAt f i 0+(CountAt f i 1+(CountAt f i 2+(CountAt f i 3+TailPrice f i))).
Proof. reflexivity. Qed.

Lemma second_part f i :
    OrdinaryUses f i 1=SecondUse f i 0+(SecondUse f i 1+
      (SecondUse f i 2+(SecondUse f i 3+TailSecond f i))).
Proof. exact (append_cost Errors (Ticket f i) (ReachLevel 1)). Qed.

Theorem log_law : LogLaw.
Proof.
  intros f i.
  exact (eq_trans (eq_sym (charge_law f i))
    (f_equal (fun v=>CountAt f i 0+v) (append_cost Errors (Ticket f i) total))).
Qed.

Theorem same_weight_law : SameWeightLaw.
Proof.
  intros f i h a.
  pose proof (proj1 (histogram_law _) (proj2 h) i a) as t.
  exact (eq_trans (eq_sym (charge_law f i)) (eq_trans (paid_perm total _ _ t) (charge_law f 0))).
Qed.

Theorem end_bill_law : EndBillLaw.
Proof.
  intros f i h t. pose proof (first_aux i t) as hi.
  pose proof (proj2 h i hi) as p. pose proof (levels_law f i) as q.
  destruct (source_law f i (proj1 h) t) as [r s].
  change (Bill f i<=38) in p.
  change (OrdinaryUses f i 0+OrdinaryUses f i 1<=Bill f i) in q.
  change (25<=OrdinaryUses f i 0) in r. change (13<=OrdinaryUses f i 1) in s.
  change (Bill f i=38 /\ OrdinaryUses f i 0=25 /\ OrdinaryUses f i 1=13). lia.
Qed.

Theorem middle_data_law : MiddleDataLaw.
Proof. vm_compute. reflexivity. Qed.

Theorem bridge_law : BridgeLaw.
Proof. vm_compute. reflexivity. Qed.

Theorem base_law : BaseLaw.
Proof.
  intros i [g|g];unfold eqN in g;subst i;repeat apply conj;reflexivity.
Qed.

Lemma rest_domain e : In e rest <-> 4<=e /\ e<28.
Proof. change (In e (seq 4 24) <-> 4<=e /\ e<28). rewrite in_seq. lia. Qed.

Theorem tail_floor_law : TailFloorLaw.
Proof.
  intros f i h t.
  refine (Nat.le_trans _ _ _ (Nat.le_refl 36) _).
  assert (s:TailPrice LocalCall i=36) by exact (proj1 (base_law i t)).
  rewrite <-s. apply sum_lower.
  intros e g. exact (local_floor_law f i e (proj1 (proj1 h)) (first_aux i t) (proj2 (proj1 (rest_domain e) g))).
Qed.

Lemma rigidity r a b (p:forall e,In e r -> a e<=b e)
    (h:SumOver r b<=SumOver r a) : forall e,In e r -> a e=b e.
Proof.
  induction r as [|j r ih];[intros e v;inversion v|].
  pose proof (p j (or_introl eq_refl)) as s.
  assert (t:forall e,In e r -> a e<=b e) by (intros e u;apply p;right;exact u).
  pose proof (sum_lower r a b t) as v.
  change (b j+SumOver r b<=a j+SumOver r a) in h.
  intros e [eq|u];[subst e;lia|apply ih;[exact t|lia|exact u]].
Qed.


Lemma mid_data i (g:Inside i) :
    CountAt LocalCall i 0=2 /\ WeightedUses LocalCall i 1=13.
Proof.
  change (0<i /\ i<7) in g.
  assert (m:In i (indicesFromOne 7)) by (change (In i (seq 1 6));apply in_seq;lia).
  pose proof (proj1 (forallb_forall _ _) middle_data_law i m) as p.
  unfold MiddleData,andB,sameN in p. rewrite andb_true_iff,!Nat.eqb_eq in p. exact p.
Qed.

Lemma through f i k (h:Capped f) (a:i<8) :
    WeightedUses f i k=WeightedUses f 0 k.
Proof.
  exact (eq_trans (threshold_law f i k (proj2 (proj1 h)) a)
    (eq_sym (threshold_law f 0 k (proj2 (proj1 h)) ltac:(change (0<8);lia)))).
Qed.

Lemma bridge_witness i e (h:Extreme i) (a:In e rest) :
    exists j b, Inside j /\ b<28 /\ Delivered i e=Delivered j b.
Proof.
  pose proof (proj1 (forallb_forall _ _) bridge_law e a) as q.
  unfold Bridge,andB,lessB in q. rewrite !andb_true_iff,!Nat.ltb_lt in q.
  destruct q as [[u w] [b [r s]]]. destruct h as [d|d];unfold eqN in d;subst i.
  - exists (Peer e),(PeerEvent e). exact (conj (conj u w) (conj b (from_word _ _ r))).
  - exists (Opp (Peer e)),(PeerEvent e).
    split;[|exact (conj b (from_word _ _ s))].
    change (0<Peer e) in u. change (Peer e<7) in w.
    change (0<7-Peer e /\ 7-Peer e<7). lia.
Qed.

Lemma mid_second f (h:Capped f) (single:CountAt f 0 0<=1)
    i e (g:Inside i) (u:e<28) :
    SecondUse f i e=SecondUse LocalCall i e.
Proof.
  assert (a:i<8) by (change (0<i /\ i<7) in g;lia).
  assert (t:OrdinaryUses f 0 1=13) by exact (proj2 (proj2 (end_bill_law f 0 h (or_introl eq_refl)))).
  assert (w:WeightedUses f i 1=13).
  { rewrite (through _ _ _ h a),uses,t.
    change ((if 1<?CountAt f 0 0 then 1 else 0)+13=13).
    rewrite (proj2 (Nat.ltb_ge _ _) single);reflexivity. }
  assert (r:WeightedUses LocalCall i 1=13) by exact (proj2 (mid_data i g)).
  pose (l:=0::Errors).
  assert (ok:forall k,In k l -> k<28) by
    (intros k [<-|q];[lia|exact (edge_bound _ q)]).
  assert (cnt:forall d,WeightedUses d i 1=SumOver l (SecondUse d i))
    by (intro d;exact (append_cost l (Ticket d i) (ReachLevel 1))).
  rewrite cnt in w,r.
  assert (m:forall j,In j l -> SecondUse LocalCall i j<=SecondUse f i j).
  { intros j v. exact (count_mono 1 (Ticket LocalCall i j) (Ticket f i j)
      (local_floor_law _ _ _ (proj1 (proj1 h)) a (ok _ v))). }
  symmetry. apply (rigidity l _ _ m);[lia|]. right. apply in_seq;unfold twentyEight;lia.
Qed.

Lemma tail_seconds f (h:Capped f) (single:CountAt f 0 0<=1)
    i (g:Extreme i) : TailSecond f i=12.
Proof.
  refine (eq_trans _ (proj1 (proj2 (base_law i g)))).
  apply sum_same. intros e t.
  destruct (bridge_witness _ _ g t) as [j [b [u [m r]]]].
  pose proof (mid_second _ h single j b u m) as a.
  unfold SecondUse,Ticket in a |- *. rewrite r;exact a.
Qed.

Lemma one_at_two x y z t
    (s:(if 1<?x then 1 else 0)+((if 1<?y then 1 else 0)+
        ((if 1<?z then 1 else 0)+((if 1<?t then 1 else 0)+12)))=13)
    (p:x+y+z+t<=2) :
    (x=2 /\ y=0 /\ z=0 /\ t=0) \/ (x=0 /\ y=2 /\ z=0 /\ t=0) \/
    (x=0 /\ y=0 /\ z=2 /\ t=0) \/ (x=0 /\ y=0 /\ z=0 /\ t=2).
Proof.
  destruct (1<?x) eqn:a;[apply Nat.ltb_lt in a;lia|].
  destruct (1<?y) eqn:b;[apply Nat.ltb_lt in b;lia|].
  destruct (1<?z) eqn:c;[apply Nat.ltb_lt in c;lia|].
  destruct (1<?t) eqn:d;[apply Nat.ltb_lt in d;lia|discriminate].
Qed.

Lemma small_slot f (h:Capped f) (s:CountAt f 0 0<=1)
    i (v:Extreme i) :
    (CountAt f i 0=2 /\ CountAt f i 1=0 /\ CountAt f i 2=0 /\ CountAt f i 3=0) \/
    (CountAt f i 0=0 /\ CountAt f i 1=2 /\ CountAt f i 2=0 /\ CountAt f i 3=0) \/
    (CountAt f i 0=0 /\ CountAt f i 1=0 /\ CountAt f i 2=2 /\ CountAt f i 3=0) \/
    (CountAt f i 0=0 /\ CountAt f i 1=0 /\ CountAt f i 2=0 /\ CountAt f i 3=2).
Proof.
  pose proof (end_bill_law f i h v) as [b [_ a]].
  pose proof (tail_floor_law f i h v) as c.
  change (OrdinaryUses f i 1=13) in a. change (Bill f i=38) in b.
  change (36<=TailPrice f i) in c.
  rewrite cost_part in b. rewrite second_part,(tail_seconds f h s i v) in a.
  apply one_at_two;[exact a|lia].
Qed.

Theorem no_one_law : NoOneLaw.
Proof.
  intros f h eq. change (CountAt f 0 0=1) in eq.
  pose proof (small_slot _ h ltac:(lia) 0 (or_introl eq_refl)) as s;lia.
Qed.

Lemma heavy f (h:Capped f) (d:CountAt f 0 0=2) : DoubleAll f.
Proof.
  intros i a.
  assert (c:Bill f i<=38) by exact (proj2 h i a).
  assert (t:Bill f 0=38) by exact (proj1 (end_bill_law f 0 h (or_introl eq_refl))).
  assert (w:WeightedBill f (Extra 0) i=WeightedBill f (Extra 0) 0) by exact
      (same_weight_law _ _ (proj1 h) a).
  assert (y:WeightedBill f (Extra 0) 0=40).
  { pose proof (log_law f 0) as k. change (WeightedBill f (Extra 0) 0=CountAt f 0 0+Bill f 0) in k. lia. }
  pose proof (log_law f i) as g. change (WeightedBill f (Extra 0) i=CountAt f i 0+Bill f i) in g.
  assert (p:25<=OrdinaryUses f i 0 /\ 13<=OrdinaryUses f i 1).
  { pose proof (through f i 0 h a) as c1. pose proof (through f i 1 h a) as c2.
    pose proof (proj2 (end_bill_law f 0 h (or_introl eq_refl))) as [u v].
    change (OrdinaryUses f 0 0=25) in u. change (OrdinaryUses f 0 1=13) in v.
    rewrite !uses,u in c1. rewrite !uses,v in c2.
    assert (l:forall k j,ReachLevel k (Ticket f j 0)=(if k<?CountAt f j 0 then 1 else 0))
      by reflexivity.
    rewrite !l,d in c1,c2.
    destruct (0<?CountAt f i 0),(1<?CountAt f i 0);cbn [Nat.ltb Nat.eqb Nat.leb] in c1,c2;lia. }
  pose proof (levels_law f i) as b.
  change (OrdinaryUses f i 0+OrdinaryUses f i 1<=Bill f i) in b.
  change (Bill f i=38 /\ CountAt f i 0=2 /\ WeightedBill f (Extra 0) i=40). lia.
Qed.

Theorem dichotomy_law : DichotomyLaw.
Proof.
  intros f h. assert (t:Bill f 0=38) by exact (proj1 (end_bill_law f 0 h (or_introl eq_refl))).
  pose proof (tail_floor_law f 0 h (or_introl eq_refl)) as a.
  change (36<=TailPrice f 0) in a.
  assert (v:CountAt f 0 0<=2) by (rewrite cost_part in t;lia).
  assert (q:CountAt f 0 0<>1) by exact (no_one_law f h).
  destruct (Nat.eq_dec (CountAt f 0 0) 2) as [g|g];[right;exact (heavy f h g)|].
  left. split;[exact h|]. intros i hi.
  assert (y:WeightedBill f (Extra 0) 0=CountAt f 0 0+Bill f 0) by exact (log_law _ _).
  assert (w:WeightedBill f (Extra 0) i=WeightedBill f (Extra 0) 0) by exact
    (same_weight_law _ _ (proj1 h) hi).
  change (WeightedBill f (Extra 0) i<=38);lia.
Qed.

Theorem inside_law : InsideLaw.
Proof.
  intros f i e h g a.
  assert (b:i<8) by (change (0<i /\ i<7) in g;lia).
  assert (u:2<=CountAt f i 0).
  { pose proof (proj1 (mid_data i g)) as s.
    rewrite <-s. exact (local_floor_law f i 0 (proj1 (proj1 (proj1 h))) b ltac:(change (0<28);lia)). }
  assert (z:WeightedBill f (Extra 0) i<=38) by exact (proj2 h i b).
  assert (k:WeightedBill f (Extra 0) i=CountAt f i 0+Bill f i) by exact (log_law _ _).
  assert (m:Bill LocalCall i=36) by exact (proj1 (proj2 thirty_six_law) i b).
  assert (v:Bill f i<=Bill LocalCall i) by lia.
  assert (s:forall j,In j Errors -> CountAt LocalCall i j<=CountAt f i j)
    by (intros j t;exact (local_floor_law _ _ _ (proj1 (proj1 (proj1 h))) b (edge_bound _ t))).
  symmetry. apply (rigidity Errors _ _ s v). apply in_seq. change (e<28) in a. unfold twentyEight;lia.
Qed.

Lemma routine f (h:Joint f) i e (g:Extreme i) (a:In e rest) :
    CountAt f i e=CountAt LocalCall i e.
Proof.
  destruct (bridge_witness i e g a) as [j [b [u [m r]]]].
  unfold CountAt. rewrite r. exact (inside_law _ _ _ h u m).
Qed.

Lemma spare f (h:Joint f) i (g:Extreme i) : CountAt f i 0=0.
Proof.
  assert (a:Bill f i=38) by exact (proj1 (end_bill_law f i (proj1 h) g)).
  assert (b:WeightedBill f (Extra 0) i<=38) by exact (proj2 h _ (first_aux _ g)).
  assert (t:WeightedBill f (Extra 0) i=CountAt f i 0+Bill f i) by exact (log_law f i).
  lia.
Qed.

Lemma row_slot (p:nat->nat) a (b:0<a /\ a<4)
  (t:p 0=0) (q:p 1=(if 1=?a then 2 else 0))
  (u:p 2=(if 2=?a then 2 else 0)) (v:p 3=(if 3=?a then 2 else 0)) :
    forall e,e<4 -> p e=(if e=?a then 2 else 0).
Proof.
  intros e he. assert (i:e=0 \/ e=1 \/ e=2 \/ e=3) by lia.
  destruct i as [e0|[e0|[e0|e0]]];subst e;try assumption.
  rewrite (proj2 (Nat.eqb_neq 0 a) ltac:(lia)). exact t.
Qed.

Lemma slot f (h:Joint f) i (g:Extreme i) :
    exists a,UnitSlot a /\ forall e,e<28 ->
      CountAt f i e=(if e=?a then 2 else CountAt LocalCall i e).
Proof.
  pose proof (spare f h i g) as t.
  pose proof (spare f h 0 (or_introl eq_refl)) as z.
  pose proof (small_slot f (proj1 h) ltac:(lia) i g) as s.
  assert (v:exists a, (0<a /\ a<4) /\ forall e,e<4 ->
    CountAt f i e=(if e=?a then 2 else 0)).
  { destruct s as [q|[q|[q|q]]];[lia|exists 1|exists 2|exists 3];
    split;[lia|apply row_slot;cbn [Nat.eqb];lia|lia|apply row_slot;cbn [Nat.eqb];lia|lia|apply row_slot;cbn [Nat.eqb];lia]. }
  destruct v as [a [ha r]]. exists a. split;[exact ha|].
  intros e b. destruct (lt_dec e 4) as [c|c].
  - pose proof (proj2 (proj2 (base_law i g))) as u.
    pose proof (FragilePositions.first_aux 4 _ u e c) as m. apply Nat.eqb_eq in m.
    rewrite m;exact (r e c).
  - rewrite (proj2 (Nat.eqb_neq e a) ltac:(lia)).
    apply (routine f h i e g),rest_domain;lia.
Qed.

Lemma left_code a b e n :
    choose (TwoMore a b 0 e) two n=if e=?a then 2 else n.
Proof. unfold TwoMore,choose,andB,orB,sameN,zero,seven. destruct (e=?a);reflexivity. Qed.

Lemma right_code a b e n :
    choose (TwoMore a b 7 e) two n=if e=?b then 2 else n.
Proof. unfold TwoMore,choose,andB,orB,sameN,zero,seven. destruct (e=?b);reflexivity. Qed.

Lemma mid_code a b i e n (q:i<>0) (p:i<>7) :
    choose (TwoMore a b i e) two n=n.
Proof. unfold TwoMore,choose,andB,orB,sameN,zero,seven.
  rewrite (proj2 (Nat.eqb_neq _ _) q),(proj2 (Nat.eqb_neq _ _) p). reflexivity. Qed.

Theorem necessity_law : NecessityLaw.
Proof.
  intros f h. destruct (slot f h 0 (or_introl eq_refl)) as [a [b c]].
  destruct (slot f h 7 (or_intror eq_refl)) as [u [v w]].
  exists a,u. split;[exact b|]. split;[exact v|].
  intros i e g s. change (i<8) in g. unfold eqN,PatternCost.
  destruct (Nat.eq_dec i 0) as [->|q];[rewrite left_code;exact (c e s)|].
  destruct (Nat.eq_dec i 7) as [->|p];[rewrite right_code;exact (w e s)|].
  rewrite (mid_code _ _ _ _ _ q p).
  exact (inside_law f i e h ltac:(change (0<i /\ i<7);lia) s).
Qed.

Lemma first_free f (h:AmongNine f) : CountAt f 0 0=0.
Proof.
  destruct h as [a [b [p [_ s]]]].
  pose proof (s 0 0 ltac:(change (0<8);lia) ltac:(change (0<28);lia)) as u.
  assert (d:0<a) by exact (proj1 p).
  unfold eqN,PatternCost in u. rewrite u,left_code.
  rewrite (proj2 (Nat.eqb_neq 0 a) ltac:(lia)). reflexivity.
Qed.

Theorem criterion_law : CriterionLaw.
Proof.
  intros f h. split.
  - intro g. destruct (dichotomy_law f h) as [p|p];[exact (proj2 p)|].
    assert (v:CountAt f 0 0=2) by exact (proj1 (proj2 (p 0 ltac:(change (0<8);lia)))).
    pose proof (first_free f g). lia.
  - intro p;exact (necessity_law _ (conj h p)).
Qed.

Theorem iff_law : IffLaw.
Proof.
  intros f h. split;[exact (first_free _)|]. intro z.
  destruct (dichotomy_law f h) as [p|p];[exact (necessity_law _ p)|].
  assert (v:CountAt f 0 0=2) by exact (proj1 (proj2 (p 0 ltac:(change (0<8);lia)))).
  change (CountAt f 0 0=0) in z. lia.
Qed.

Theorem free_law : FreeLaw.
Proof.
  intros f h. split.
  - intro n. destruct (dichotomy_law _ h) as [p|p];[exfalso;exact (n (necessity_law _ p))|exact p].
  - intros d n.
    assert (v:CountAt f 0 0=2) by exact (proj1 (proj2 (d 0 ltac:(change (0<8);lia)))).
    pose proof (first_free f n);lia.
Qed.

Lemma compareAt f g a b j k
    (h:Placed f a b) (p:Placed g j k) (t:SameLength f g)
    i e (hi:i<8) (he:e<28) :
    PatternCost a b i e=PatternCost j k i e.
Proof. exact (eq_trans (eq_sym (h _ _ hi he)) (eq_trans (t _ _ hi he) (p _ _ hi he))). Qed.

Lemma blank_head i e (h:Extreme i) (p:e<4) : CountAt LocalCall i e=0.
Proof.
  pose proof (proj2 (proj2 (base_law i h))) as a.
  exact (proj1 (Nat.eqb_eq _ _) (FragilePositions.first_aux 4 _ a e p)).
Qed.

Theorem separating_law : SeparatingLaw.
Proof.
  intros f g a b j k u v x y h p. split.
  - intro t. assert (l:a<4) by exact (proj2 u). assert (r:b<4) by exact (proj2 v).
    pose proof (compareAt _ _ _ _ _ _ h p t 0 a ltac:(lia) ltac:(lia)) as s.
    pose proof (compareAt _ _ _ _ _ _ h p t 7 b ltac:(lia) ltac:(lia)) as w.
    unfold PatternCost in s,w.
    rewrite !left_code,(blank_head 0 a (or_introl eq_refl) l),Nat.eqb_refl in s.
    rewrite !right_code,(blank_head 7 b (or_intror eq_refl) r),Nat.eqb_refl in w.
    split.
    + destruct (a=?j) eqn:e;[apply Nat.eqb_eq in e;exact e|discriminate].
    + destruct (b=?k) eqn:e;[apply Nat.eqb_eq in e;exact e|discriminate].
  - intros [e w]. unfold eqN in e,w. subst j k.
    intros i u1 hi v1. exact (eq_trans (h _ _ hi v1) (eq_sym (p _ _ hi v1))).
Qed.

Lemma alone s i (h:In i s) (p:length s=1) : label s 0=i.
Proof.
  destruct s as [|a [|b s]];try discriminate.
  destruct h as [e|h];[exact e|inversion h].
Qed.

Theorem access_law : AccessLaw.
Proof.
  intros w i e a b.
  pose proof (proj2 (proj1 (meaning_law (Delivered i e) i) (proj1 (trace_law i e a b)))) as g.
  unfold Ticket,AtDesk,Switch,chooseRow,equalRequest.
  destruct (sameN (total (Origins (Delivered i e))) one) eqn:h;[|reflexivity].
  apply Nat.eqb_eq in h.
  pose proof (alone _ _ g h) as t.
  change (label (Origins (Delivered i e)) zero=i) in t. rewrite t. reflexivity.
Qed.

Theorem panels_law : PanelsLaw.
Proof. vm_compute. split;reflexivity. Qed.

Lemma copy_table w i (hi:i<8) p (h:TableOK (Switch (w i)) i (w i) p=true) :
    TableOK (AtDesk w) i (w i) p=true.
Proof.
  pose (f:=AtDesk w). pose (g:=Switch (w i)).
  assert (t:forall e,e<28 -> Ticket f i e=Ticket g i e) by (intros;apply access_law;assumption).
  assert (a:PlainLog f i=PlainLog g i).
  { unfold PlainLog,mapHist. apply map_ext_in. intros e u;exact (t e (edge_bound _ u)). }
  assert (r:Journal f i=Journal g i).
  { unfold Journal. rewrite a,(t zero ltac:(change (0<28);lia)). reflexivity. }
  assert (v:Totals f i=Totals g i) by (unfold Totals;rewrite r;reflexivity).
  assert (b:Bill f i=Bill g i).
  { apply sum_same. intros e u. exact (f_equal total (t e (edge_bound _ u))). }
  assert (z:WeightedBill f (Extra zero) i=WeightedBill g (Extra zero) i).
  { exact (eq_trans (eq_sym (charge_law _ _))
     (eq_trans (f_equal (fun l=>applyCost l total) r) (charge_law _ _))). }
  change (TableOK g i (w i) p=true) in h. unfold TableOK in h. apply andb_true_iff in h.
  change (TableOK f i (w i) p=true). unfold TableOK. rewrite v,b,z.
  apply andb_true_iff. split;[|exact (proj2 h)].
  apply forallb_forall. intros e u. pose proof (edge_bound e u) as c.
  assert (y:CountAt f i e=CountAt g i e) by exact (f_equal total (t _ c)).
  unfold PerCase. rewrite (t e c),y.
  exact (proj1 (forallb_forall _ _) (proj1 h) _ u).
Qed.

Lemma menu_rule (F:nat->bool) a b i (ha:UnitSlot a) (hb:UnitSlot b)
    (h:applyB (orB (sameN i zero) (sameN i seven))
       (each (indicesFromOne four) F) (F twentyEight)=true) :
  F (Resolve a b i)=true.
Proof.
  unfold Resolve,choose. unfold orB,applyB in h.
  assert (q:forall t,UnitSlot t -> In t (indicesFromOne four)).
  { intros t u. change (In t (seq 1 3)). apply in_seq. change (0<t /\ t<4) in u;lia. }
  destruct (sameN i zero), (sameN i seven);[exact (proj1 (forallb_forall _ _) h _ (q _ ha))|
    exact (proj1 (forallb_forall _ _) h _ (q _ ha))|exact (proj1 (forallb_forall _ _) h _ (q _ hb))|exact h].
Qed.

Theorem menu_law : MenuLaw.
Proof.
  intros a b ha hb i hi.
  pose proof (FragilePositions.first_aux 8 ShortList (proj1 panels_law) i hi) as q.
  exact (copy_table (Resolve a b) _ hi off
    (menu_rule (fun k=>TableOK (Switch k) i k off) a b i ha hb q)).
Qed.

Theorem extra_law : ExtraLaw.
Proof.
  intros i hi. exact (copy_table _ _ hi _ (FragilePositions.first_aux 8 LongList (proj2 panels_law) i hi)).
Qed.

Lemma cases_ok w p (h:RunBook w p) i (a:i<8) :
    belowAll twentyEight (PerCase (AtDesk w) i (w i))=true /\
    Totals (AtDesk w) i=onWhich p lateCounts counts /\
    Bill (AtDesk w) i=choose p thirtyEight (FloorAt i) /\
    WeightedBill (AtDesk w) (Extra zero) i=choose p forty thirtyEight.
Proof.
  pose proof (h i a) as t. unfold TableOK,andB,sameN,eqB,lit in t.
  rewrite !andb_true_iff,!Nat.eqb_eq in t.
  destruct t as [u [r v]]. split;[exact u|]. split;[|exact v].
  unfold sameRequest in r. destruct (list_eq_dec _ _ _);[assumption|discriminate].
Qed.

Lemma event_ok w p (h:RunBook w p) i e (a:i<8) (b:e<28) :
    WorksAt (Delivered i e) (Ticket (AtDesk w) i e) /\ In (Ticket (AtDesk w) i e) schedule /\
    CountAt (AtDesk w) i e=Target i (w i) e.
Proof.
  pose proof (FragilePositions.first_aux 28 _ (proj1 (cases_ok _ _ h _ a)) e b) as t.
  unfold PerCase,Verified,andB,sameN in t. rewrite !andb_true_iff,Nat.eqb_eq in t.
  destruct t as [[v d] [g j]]. split.
  - split;[|exact (proj1 (decision_law _ _) d)].
    intros k u. pose proof (proj1 (forallb_forall _ _) v k u) as r.
    rewrite andb_true_iff,!Nat.leb_le in r. exact r.
  - exact (conj (allowed_in _ g) j).
Qed.

Lemma all_listed w p (h:RunBook w p) i (a:i<8)
    s (r:In s (Journal (AtDesk w) i)) : In s schedule.
Proof.
  destruct r as [<-|t].
  - exact (proj1 (proj2 (event_ok _ _ h i 0 a ltac:(lia)))).
  - apply in_map_iff in t. destruct t as [e [<- u]].
    exact (proj1 (proj2 (event_ok _ _ h _ _ a (edge_bound _ u)))).
Qed.

Lemma here w p (h:RunBook w p) i (a:i<8) j (b:j<7) :
    measure (requested j) (Journal (AtDesk w) i)=label (onWhich p lateCounts counts) j.
Proof.
  rewrite <-(proj1 (proj2 (cases_ok _ _ h i a))).
  exact (lookup_aux (fun k=>measure (requested k) (Journal (AtDesk w) i)) j b).
Qed.

Theorem recovery_law : RecoveryLaw.
Proof.
  intros w p h;split.
  - intros i e a b. exact (proj1 (event_ok _ _ h _ _ a b)).
  - apply (proj2 (histogram_law _)). intros i hi.
    apply (proj2 (Permutation_count_occ (list_eq_dec Nat.eq_dec) _ _)).
    intro s. destruct (in_dec (list_eq_dec Nat.eq_dec) s schedule) as [m|m].
    + destruct (menu _ m) as [j [b <-]].
      exact (eq_trans (here _ _ h _ hi _ b) (eq_sym (here _ _ h 0 ltac:(lia) _ b))).
    + exact (eq_trans (absent _ _ (fun t=>m (all_listed _ _ h _ hi _ t)))
      (eq_sym (absent _ _ (fun t=>m (all_listed _ _ h 0 ltac:(lia) _ t))))).
Qed.

Lemma match_target a b i e (u:i<8) (v:e<28) :
    Target i (Resolve a b i) e=PatternCost a b i e.
Proof.
  unfold Target,PatternCost.
  destruct (Nat.eq_dec i 0) as [->|t];[rewrite left_code;reflexivity|].
  destruct (Nat.eq_dec i 7) as [->|s];[rewrite right_code;reflexivity|].
  rewrite (mid_code _ _ _ _ _ t s).
  assert (x:Resolve a b i=twentyEight).
  { unfold Resolve,choose,sameN,zero,seven.
    rewrite (proj2 (Nat.eqb_neq _ _) t),(proj2 (Nat.eqb_neq _ _) s);reflexivity. }
  rewrite x. unfold sameN,twentyEight.
  rewrite (proj2 (Nat.eqb_neq e 28) ltac:(lia)). reflexivity.
Qed.

Theorem attain_law : AttainLaw.
Proof.
  intros a b p q. pose proof (menu_law _ _ p q) as h.
  split.
  - split.
    + split;[exact (recovery_law _ _ h)|]. intros i u.
      assert (r:Bill (Nine a b) i=FloorAt i) by
        exact (proj1 (proj2 (proj2 (cases_ok _ _ h i u)))).
      change (Bill (Nine a b) i<=38). rewrite r.
      unfold FloorAt,choose,thirtySix,thirtyEight. destruct (orB _ _);lia.
    + intros i u.
      exact (Nat.eq_le_incl _ _ (proj2 (proj2 (proj2 (cases_ok _ _ h i u))))).
  - intros i e u v.
    exact (eq_trans (proj2 (proj2 (event_ok _ _ h _ _ u v))) (match_target a b i e u v)).
Qed.

Theorem tenth_law : TenthLaw.
Proof.
  pose proof (recovery_law _ _ extra_law) as d.
  assert (p:Capped LargeDesk).
  { split;[exact d|]. intros i h.
    exact (Nat.eq_le_incl _ _ (proj1 (proj2 (proj2 (cases_ok _ _ extra_law i h))))). }
  assert (u:DoubleAll LargeDesk).
  { intros i h. destruct (proj2 (proj2 (cases_ok _ _ extra_law i h))) as [g k].
    change (Bill LargeDesk i=38) in g. change (WeightedBill LargeDesk (Extra 0) i=40) in k.
    pose proof (log_law LargeDesk i) as z.
    change (WeightedBill LargeDesk (Extra 0) i=CountAt LargeDesk i 0+Bill LargeDesk i) in z.
    split;[exact g|]. split;[change (CountAt LargeDesk i 0=2);lia|exact k]. }
  exact (conj p (conj u (proj2 (free_law _ p) u))).
Qed.

Theorem uniqueness_law : UniquenessLaw.
Proof.
  intros f h. destruct (necessity_law _ h) as [a [b [p [q t]]]].
  pose proof (proj2 (attain_law _ _ p q)) as x.
  exists a,b. split;[exact p|]. split;[exact q|]. split.
  - exact (proj2 (separating_law _ _ _ _ _ _ p q p q t x) (conj eq_refl eq_refl)).
  - intros j k u v e.
    exact (proj1 (separating_law _ _ _ _ _ _ p q u v t (proj2 (attain_law _ _ u v))) e).
Qed.

Theorem grid_law : GridLaw.
Proof.
  split;[reflexivity|]. intro a.
  change (In a (seq 1 3) <-> 0<a /\ a<4). rewrite in_seq;lia.
Qed.

Theorem only_ends_law : OnlyEndsLaw.
Proof.
  intros f h;split.
  - intro g. destruct (dichotomy_law _ h) as [p|p];[exact (necessity_law _ p)|].
    assert (a:Bill f 1=36) by exact (g 1 ltac:(change (0<1 /\ 1<7);lia)).
    assert (b:Bill f 1=38) by exact (proj1 (p 1 ltac:(change (1<8);lia))).
    lia.
  - intros g i d. assert (s:Joint f) by exact (conj h (proj1 (criterion_law _ h) g)).
    assert (ci:CountAt f i 0=2) by exact
      (eq_trans (inside_law f i 0 s d ltac:(change (0<28);lia)) (proj1 (mid_data _ d))).
    assert (a:i<8) by (change (0<i /\ i<7) in d;lia).
    assert (x:WeightedBill f (Extra 0) i=CountAt f i 0+Bill f i) by exact (log_law _ _).
    assert (y:WeightedBill f (Extra 0) i<=38) by exact (proj2 s i a).
    assert (z:38<=WeightedBill f (Extra 0) i) by exact (weighted_lower_law _ _ (proj1 h) a).
    change (Bill f i=36);lia.
Qed.

Theorem saturation_law : SaturationLaw.
Proof.
  intros f i h d hi.
  assert (a:forall k,OrdinaryUses f i k=OrdinaryUses f 0 k).
  { intro k. pose proof (through f i k h hi) as t.
    assert (x:CountAt f i 0=2) by exact (proj1 (proj2 (d i hi))).
    assert (y:CountAt f 0 0=2) by exact (proj1 (proj2 (d 0 ltac:(change (0<8);lia)))).
    assert (l:forall j,ReachLevel k (Ticket f j 0)=(if k<?CountAt f j 0 then 1 else 0)) by reflexivity.
    rewrite !uses,!l,x,y in t;lia. }
  destruct (proj2 (end_bill_law f 0 h (or_introl eq_refl))) as [x y].
  exact (conj (eq_trans (a _) x) (eq_trans (a _) y)).
Qed.

Theorem example_law : ExampleLaw.
Proof.
  pose proof (proj1 (proj2 tenth_law)) as p.
  exact (conj (proj1 (proj2 (p 0 ltac:(change (0<8);lia))))
       (conj (proj1 (p 1 ltac:(change (1<8);lia))) (proj2 (proj2 (p 1 ltac:(change (1<8);lia)))))).
Qed.
