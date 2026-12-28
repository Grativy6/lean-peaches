import FragilePositions

/-! A shortest private callback when positions 7 and 6 have double weight. -/
namespace ThirtyEight
open RunNames LineItems BlindTables SecondPeak OneMoreBit CallSheet TwoAtTheTill FiveFaces BeforeTheTrip TheCallback QuietCall FragilePositions

def sameHistory (v w : History) := v.Perm w
def measure (s : Row) (v : History) := v.count s
def insertRow (s : Row) (v : History) := s::v
def applyCost (v : History) (f : Row → Nat) := mass (v.map f)
def schedule : History := [[],[1],[2],[4],[1,2],[1,7],[2,7]]
def requested (j : Nat) := atRow schedule j
def allowed (s : Row) := schedule.contains s
def counts : Row := [4,4,4,4,3,4,6]
def spareA : Bits := [false,false,false,false,false,true,true,false]
def spareH : Bits := [true,true,true,true,true,false,false,true]
def groupABE : Row := [0,1,4]
def groupDGH : Row := [3,6,7]
def twentyFive : Nat := 25
def thirteen : Nat := 13
def thirtyEight : Nat := 38
def twentyFourN : Nat := 24
def twelveN : Nat := 12
def indicesFromOne (n : Nat) := (indices n).drop 1

def Ticket : Desk → Nat → Nat → Row :=
fun f i e => f (Delivered i e)

def PlainLog : Desk → Nat → History :=
fun f i => mapHist (Ticket f i) Errors

def Journal : Desk → Nat → History :=
fun f i => insertRow (Ticket f i zero) (PlainLog f i)

def Unlinked : Desk → Prop :=
fun f => Hides f (Extra zero)

def FairLog : Desk → Prop :=
fun f => allN (fun i => implies (ltN i eight) (sameHistory (Journal f i) (Journal f zero)))

def ReachLevel : Nat → Row → Nat :=
fun k s => choose (lessB k (total s)) one zero

def OrdinaryUses : Desk → Nat → Nat → Nat :=
fun f i k => applyCost (PlainLog f i) (ReachLevel k)

def WeightedUses : Desk → Nat → Nat → Nat :=
fun f i k => applyCost (Journal f i) (ReachLevel k)

def OtherUses : Desk → Nat → Nat → Nat :=
fun f i k => applyCost (mapHist (Ticket f i) (indicesFromOne twentyEight)) (ReachLevel k)

def ThresholdSum : Desk → Nat → Nat :=
fun f i => addN (OrdinaryUses f i zero) (OrdinaryUses f i one)

def Extreme : Nat → Prop :=
fun i => either (eqN i zero) (eqN i seven)

def FloorAt : Nat → Nat :=
fun i => choose (orB (sameN i zero) (sameN i seven)) thirtyEight thirtySix

def Protects : Desk → Prop :=
fun f => both (Honors f) (Unlinked f)

def Under : Desk → Nat → Prop :=
fun f m => allN (fun i => implies (ltN i eight) (leN (Bill f i) m))

def Feasible : Nat → Prop :=
fun m => someDesk (fun f => both (Protects f) (Under f m))

def AverageAtMost : Desk → Nat → Prop :=
fun f m => allN (fun i => implies (ltN i eight) (leN (WeightedBill f (Extra zero) i) m))

def WeightedFeasible : Nat → Prop :=
fun m => someDesk (fun f => both (Protects f) (AverageAtMost f m))

def Exception : Bits → Bool :=
fun z => orB (sameWord z spareA) (sameWord z spareH)

def Prefer : Row → Bool :=
fun u => orB (sameRequest u groupABE) (sameRequest u groupDGH)

def ThreeWay : Row → Nat :=
fun u => choose (Prefer u) five
   (choose (Separates u (askTwo two seven)) six
    (choose (Separates u (askTwo one seven)) five four))

def Code : Bits → Nat :=
fun z => choose (lessB (total (Origins z)) two) (choose (Exception z) six zero)
   (choose (sameN (total (Origins z)) two) (OneCode (Origins z)) (ThreeWay (Origins z)))

def AnswerDesk : Desk :=
fun z => requested (Code z)

def Accepted : Nat → Nat → Bool :=
fun i e => andB (Verified (Delivered i e) (Ticket AnswerDesk i e))
  (allowed (Ticket AnswerDesk i e))

def Histogram : Nat → Row :=
fun i => mapN (fun j => measure (requested j) (Journal AnswerDesk i)) (indices seven)

def EachCost : Nat → Bool :=
fun i => andB (sameN (Bill AnswerDesk i) (FloorAt i))
    (sameN (WeightedBill AnswerDesk (Extra zero) i) thirtyEight)

def Audit : Nat → Bool :=
fun i => andB (belowAll twentyEight (Accepted i))
   (andB (sameRequest (Histogram i) counts) (EachCost i))

def Better : Desk → Desk → Prop :=
fun f g => allN (fun i => implies (ltN i eight)
    (both (leN (Bill f i) (Bill g i))
     (leN (WeightedBill f (Extra zero) i) (WeightedBill g (Extra zero) i))))

def ReceiptLaw : Prop :=
everyDesk (fun f => allN (fun i => allRows (fun s =>
  eqN (measure s (Journal f i)) (WeightOf twentyEight (Extra zero) (Visible f i s)))))

def HistogramLaw : Prop :=
everyDesk (fun f =>
  iffP (Unlinked f) (FairLog f))

def ChargeLaw : Prop :=
everyDesk (fun f => allN (fun i =>
  eqN (applyCost (Journal f i) total) (WeightedBill f (Extra zero) i)))

def ThresholdLaw : Prop :=
everyDesk (fun f => allN (fun i => allN (fun k =>
  implies (Unlinked f) (implies (ltN i eight) (eqN (WeightedUses f i k) (WeightedUses f one k))))))

def LevelsLaw : Prop :=
everyDesk (fun f => allN (fun i =>
  leN (ThresholdSum f i) (Bill f i)))

def BenchmarkLaw : Prop :=
both (eqN (WeightedUses LocalCall one zero) twentyFive)
    (eqN (WeightedUses LocalCall one one) thirteen)

def EndpointLaw : Prop :=
allN (fun i =>
  implies (Extreme i) (both (eqN (OtherUses LocalCall i zero) twentyFourN)
   (eqN (OtherUses LocalCall i one) twelveN)))

def SourceLaw : Prop :=
everyDesk (fun f => allN (fun i =>
  implies (Protects f) (implies (Extreme i)
    (both (leN twentyFive (OrdinaryUses f i zero)) (leN thirteen (OrdinaryUses f i one))))))

def LowerLaw : Prop :=
everyDesk (fun f => allN (fun i =>
  implies (Protects f) (implies (ltN i eight) (leN (FloorAt i) (Bill f i)))))

def WeightedLowerLaw : Prop :=
everyDesk (fun f => allN (fun i =>
  implies (Protects f) (implies (ltN i eight) (leN thirtyEight (WeightedBill f (Extra zero) i)))))

def AuditLaw : Prop :=
eqB (belowAll eight Audit) lit

def ValidLaw : Prop :=
Honors AnswerDesk

def CountsLaw : Prop :=
allN (fun i =>
  implies (ltN i eight) (equalRequest (Histogram i) counts))

def PrivacyLaw : Prop :=
Unlinked AnswerDesk

def AchieveLaw : Prop :=
allN (fun i =>
  implies (ltN i eight) (both (eqN (Bill AnswerDesk i) (FloorAt i))
   (eqN (WeightedBill AnswerDesk (Extra zero) i) thirtyEight)))

def OptimumLaw : Prop :=
everyDesk (fun f =>
  implies (Protects f) (Better AnswerDesk f))

def WorstLaw : Prop :=
allN (fun n =>
  iffP (Feasible n) (leN thirtyEight n))

def MeanLaw : Prop :=
allN (fun n =>
  iffP (WeightedFeasible n) (leN thirtyEight n))

def AnswerLaw : Prop :=
both (Protects AnswerDesk) (both (Under AnswerDesk thirtyEight)
   (both (AverageAtMost AnswerDesk thirtyEight) (both (deny (Feasible thirtySeven))
      (deny (WeightedFeasible thirtySeven)))))



private theorem first_aux {u : Row} (t : ∀ e∈u, e≠0) (p : Nat → Row) (s : Row) :
    (u.map p).count s=SumOver u (fun e=>choose (sameRequest (p e) s) (Extra 0 e) zero) := by
  induction u with
  | nil => rfl
  | cons e u ih =>
    have h := t e (List.mem_cons_self ..)
    have g : Extra 0 e=1 := by unfold Extra choose sameN; simp [h,one]
    rw [List.map_cons,List.count_cons,ih (fun k u=>t k (List.mem_cons_of_mem _ u))]
    change _+(if p e==s then 1 else 0) = choose (sameRequest (p e) s) (Extra 0 e) 0 +
      SumOver u _
    rw [g,Nat.add_comm]
    rfl

private theorem tail_ok : ∀ e∈indicesFromOne 28,e≠0 := by
  have p : ((indicesFromOne 28).all (fun e=>decide (e≠0)))=true := rfl
  exact fun e v=>of_decide_eq_true (List.all_eq_true.mp p e v)

theorem receipt_law : ReceiptLaw := by
  intro f i s
  let p := Ticket f i
  let u := indicesFromOne 28
  let v := fun e=>choose (sameRequest (p e) s) (Extra 0 e) zero
  change (p 0::p 0::u.map p).count s = v 0+SumOver u v
  rw [List.count_cons,List.count_cons,first_aux tail_ok p s]
  change SumOver u v+(if p 0==s then 1 else 0)+(if p 0==s then 1 else 0)=
    (if p 0==s then 2 else 0)+SumOver u v
  split <;> omega

theorem histogram_law : HistogramLaw := by
  intro f
  constructor
  · intro h i hi
    apply List.perm_iff_count.mpr
    intro s
    exact (Eq.trans (receipt_law f i s) (Eq.trans (h i hi s) (Eq.symm (receipt_law f 0 s))))
  · intro h i hi s
    have p : (Journal f i).Perm (Journal f 0) := h i hi
    exact Eq.trans (Eq.symm (receipt_law f i s)) (Eq.trans (p.count_eq s) (receipt_law f 0 s))

private theorem append_cost (r : Row) (p : Nat → Row) (s : Row → Nat) :
    applyCost (r.map p) s=SumOver r (fun j=>s (p j)) := by
  unfold applyCost SumOver mapN
  rw [List.map_map];rfl

private theorem weight_one {r : Row} (u : ∀ e∈r,e≠0) (f : Desk) (i : Nat) :
    SumOver r (fun e=>Extra 0 e*CountAt f i e)=SumOver r (CountAt f i) := by
  unfold SumOver mapN
  apply congrArg mass
  apply List.map_congr_left
  intro e t
  have h := u e t
  simp [Extra,choose,sameN,h,one]

theorem charge_law : ChargeLaw := by
  intro f i
  let u:=indicesFromOne 28
  let x:=CountAt f i 0
  change x+(x+applyCost (u.map (Ticket f i)) total) =
    2*x+SumOver u (fun e=>Extra 0 e*CountAt f i e)
  rw [weight_one tail_ok,append_cost]
  change x+(x+SumOver u (CountAt f i))=2*x+SumOver u (CountAt f i)
  omega

private theorem paid_perm (b : Row → Nat) {v w : History} (h : v.Perm w) :
    applyCost v b=applyCost w b := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (fun n=>b a+n) ih
  | swap a c s =>
    change b c+(b a+applyCost s b)=b a+(b c+applyCost s b)
    omega
  | trans _ _ a c => exact a.trans c

theorem threshold_law : ThresholdLaw := by
  intro f i k p hi
  have g := (histogram_law _).mp p
  have s : (Journal f i).Perm (Journal f 0) := g i hi
  have t : (Journal f 1).Perm (Journal f 0) := g 1 (show 1<8 by decide)
  exact paid_perm (ReachLevel k) (s.trans t.symm)

private theorem cost_if (k : Nat) (r : Row) :
    ReachLevel k r=(if k<r.length then 1 else 0) := by
  change (if decide (k<r.length) then 1 else 0)=_
  by_cases h : k<r.length
  · rw [decide_eq_true h,ite_eq_left h];rfl
  · rw [decide_eq_false h,ite_eq_right h];rfl

private theorem two_counts (s : Row) :
    ReachLevel 0 s + ReachLevel 1 s ≤ s.length := by
  rw [cost_if,cost_if]
  split <;> split <;> omega

private theorem count_mono (k : Nat) (s u : Row) (h : s.length≤u.length) :
    ReachLevel k s≤ReachLevel k u := by
  rw [cost_if,cost_if]
  split <;> split <;> omega

private theorem tally_bound (r : Row) (f : Desk) (i : Nat) :
    applyCost (r.map (Ticket f i)) (ReachLevel 0)+applyCost (r.map (Ticket f i)) (ReachLevel 1)
      ≤ SumOver r (CountAt f i) := by
  induction r with
  | nil => exact Nat.le_refl _
  | cons e r ih =>
    have b : ReachLevel 0 (Ticket f i e) + ReachLevel 1 (Ticket f i e) ≤ CountAt f i e :=
      two_counts (Ticket f i e)
    change ReachLevel 0 (Ticket f i e)+applyCost (r.map (Ticket f i)) (ReachLevel 0)+
      (ReachLevel 1 (Ticket f i e)+applyCost (r.map (Ticket f i)) (ReachLevel 1))
      ≤ CountAt f i e+SumOver r (CountAt f i)
    omega

theorem levels_law : LevelsLaw := by
  intro f i
  exact tally_bound Errors f i

theorem benchmark_law : BenchmarkLaw := by
  exact ⟨rfl,rfl⟩

theorem endpoint_law : EndpointLaw := by
  intro i a
  change i=0 ∨ i=7 at a
  rcases a with rfl|rfl <;> exact ⟨rfl,rfl⟩

private theorem monotone (r : Row) (sub : ∀ e∈r, e<28) (f : Desk)
    (h : Honors f) (i : Nat) (b : i<8) (k : Nat) :
    applyCost (r.map (Ticket LocalCall i)) (ReachLevel k)≤
      applyCost (r.map (Ticket f i)) (ReachLevel k) := by
  induction r with
  | nil => exact Nat.le_refl _
  | cons e r ih =>
    have t : CountAt LocalCall i e≤CountAt f i e :=
      local_floor_law _ _ _ h b (sub e (List.mem_cons_self ..))
    have g : ReachLevel k (Ticket LocalCall i e)≤ReachLevel k (Ticket f i e) :=
      count_mono k (Ticket LocalCall i e) (Ticket f i e) t
    exact Nat.add_le_add g (ih fun j u=>sub j (List.mem_cons_of_mem _ u))

private theorem sample_floor (f : Desk) (i k : Nat) (s : Protects f) (a : i<8) :
    WeightedUses LocalCall 1 k ≤ WeightedUses f i k := by
  have g : WeightedUses f i k=WeightedUses f 1 k := threshold_law _ _ _ s.2 a
  rw [g]
  apply monotone (0::Errors) _ _ s.1 1 (by decide)
  intro e v
  rcases List.mem_cons.mp v with rfl|v
  · decide
  · exact List.mem_range.mp v

private theorem lift_bound (r o n : Nat) (x : n≤r) (y : n+1≤o+(o+r)) :
    n+1≤o+r := by omega

private theorem increase (f : Desk) (i k n : Nat) (s : Protects f) (a : i<8)
    (b : OtherUses LocalCall i k=n) (c : WeightedUses LocalCall 1 k=n+1) :
    n+1≤OrdinaryUses f i k := by
  have m : OtherUses LocalCall i k≤OtherUses f i k := by
    apply monotone (indicesFromOne 28) _ _ s.1 i a
    intro j v
    exact List.mem_range.mp (show j∈indices 28 from List.mem_of_mem_drop v)
  have u := sample_floor f i k s a
  rw [b] at m
  rw [c] at u
  exact lift_bound _ (ReachLevel k (Ticket f i 0)) _ m u

theorem source_law : SourceLaw := by
  intro f i s g
  have v : i<8 := by change i=0 ∨ i=7 at g;omega
  exact ⟨increase f i 0 24 s v (endpoint_law i g).1 benchmark_law.1,
    increase f i 1 12 s v (endpoint_law i g).2 benchmark_law.2⟩

theorem lower_law : LowerLaw := by
  intro f i s a
  unfold FloorAt choose orB sameN
  split
  · next h =>
      have p : Extreme i := by
        rw [Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq] at h
        exact h
      have d := source_law _ _ s p
      exact Nat.le_trans (Nat.add_le_add d.1 d.2) (levels_law _ _)
  · exact thirty_six_law.2.2 _ _ s.1 a

theorem weighted_lower_law : WeightedLowerLaw := by
  intro f i s a
  have d := Nat.add_le_add (sample_floor f i 0 s a) (sample_floor f i 1 s a)
  have h : 25+13≤WeightedUses f i 0+WeightedUses f i 1 := d
  have b := tally_bound (0::Errors) f i
  have g : WeightedUses f i 0+WeightedUses f i 1≤applyCost (Journal f i) total := by
    rw [show applyCost (Journal f i) total=SumOver (0::Errors) (CountAt f i) from
      append_cost (0::Errors) (Ticket f i) total]
    exact b
  exact Nat.le_trans h (Nat.le_trans g (Nat.le_of_eq (charge_law _ _)))

set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

private theorem case_0 : Audit 0=true := by rfl
private theorem case_1 : Audit 1=true := by rfl
private theorem case_2 : Audit 2=true := by rfl
private theorem case_3 : Audit 3=true := by rfl
private theorem case_4 : Audit 4=true := by rfl
private theorem case_5 : Audit 5=true := by rfl
private theorem case_6 : Audit 6=true := by rfl
private theorem case_7 : Audit 7=true := by rfl

theorem audit_law : AuditLaw := by
  change (List.all [0,1,2,3,4,5,6,7] Audit)=true
  simp only [List.all_cons,case_0,case_1,case_2,case_3,case_4,case_5,case_6,case_7]
  rfl

private theorem result (i : Nat) (hi : i<8) :
    belowAll 28 (Accepted i)=true ∧ Histogram i=counts ∧ Bill AnswerDesk i=FloorAt i ∧
    WeightedBill AnswerDesk (Extra 0) i=38 := by
  have a : belowAll 8 Audit=true := audit_law
  have t : Audit i=true := List.all_eq_true.mp a i (List.mem_range.mpr hi)
  unfold Audit EachCost andB sameN sameRequest at t
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at t
  exact ⟨t.1,eq_of_beq t.2.1,t.2.2⟩

private theorem event (i e : Nat) (hi : i<8) (he : e<28) :
    Verified (Delivered i e) (Ticket AnswerDesk i e)=true ∧ allowed (Ticket AnswerDesk i e)=true :=
  (Bool.and_eq_true _ _).mp (List.all_eq_true.mp (result i hi).1 _ (List.mem_range.mpr he))

theorem valid_law : ValidLaw := by
  intro i e hi he
  have h := (Bool.and_eq_true _ _).mp (event i e hi he).1
  refine ⟨?_,(decision_law _ _).mp h.2⟩
  intro j mem
  exact (show 1≤j ∧ j≤7 from of_decide_eq_true (List.all_eq_true.mp h.1 j mem))

theorem counts_law : CountsLaw := by
  intro i p
  exact (result _ p).2.1

private theorem menu (s : Row) (h : s∈schedule) : ∃ j,j<7 ∧ requested j=s := by
  have e : schedule = (indices 7).map requested := rfl
  rw [e] at h
  obtain ⟨j,g,p⟩ := List.mem_map.mp h
  exact ⟨j,List.mem_range.mp g,p⟩

private theorem appears (i : Nat) (hi : i<8) (s : Row) (mem : s∈Journal AnswerDesk i) :
    s∈schedule := by
  rcases List.mem_cons.mp mem with h|h
  · rw [h]
    exact List.contains_iff_mem.mp (event i 0 hi (by decide)).2
  · obtain ⟨e,p,rfl⟩ := List.mem_map.mp h
    exact List.contains_iff_mem.mp (event i e hi (List.mem_range.mp p)).2

private theorem lookup (i j : Nat) (hi : i<8) (hj : j<7) :
    measure (requested j) (Journal AnswerDesk i)=label counts j := by
  have h : Histogram i=counts := counts_law i hi
  rw [← h]
  unfold Histogram mapN label indices seven
  simp [hj]

theorem privacy_law : PrivacyLaw := by
  apply (histogram_law _).mpr
  intro i hi
  apply List.perm_iff_count.mpr
  intro s
  by_cases m : s∈schedule
  · obtain ⟨j,b,rfl⟩ := menu _ m
    exact (lookup _ j hi b).trans (lookup 0 j (by decide) b).symm
  · exact (List.count_eq_zero.mpr (fun t=>m (appears _ hi _ t))).trans
      (List.count_eq_zero.mpr (fun t=>m (appears 0 (by decide) _ t))).symm

theorem achieve_law : AchieveLaw := by
  intro i hi
  exact (result _ hi).2.2

theorem optimum_law : OptimumLaw := by
  intro f h i b
  have e := achieve_law i b
  exact ⟨Nat.le_trans (Nat.le_of_eq e.1) (lower_law _ _ h b),
    Nat.le_trans (Nat.le_of_eq e.2) (weighted_lower_law _ _ h b)⟩

private theorem ceiling : Under AnswerDesk 38 := by
  intro i a
  have t : Bill AnswerDesk i=FloorAt i := (achieve_law _ a).1
  change Bill AnswerDesk i≤38
  rw [t]
  unfold FloorAt choose thirtySix thirtyEight
  split <;> decide

private theorem weighted_ceiling : AverageAtMost AnswerDesk 38 :=
  fun i a=>Nat.le_of_eq (achieve_law i a).2

theorem worst_law : WorstLaw := by
  intro n
  constructor
  · rintro ⟨f,h,b⟩
    exact Nat.le_trans (lower_law f 0 h (show 0<8 by decide)) (b 0 (show 0<8 by decide))
  · intro h
    exact ⟨AnswerDesk,⟨valid_law,privacy_law⟩,fun i a=>Nat.le_trans (ceiling i a) h⟩

theorem mean_law : MeanLaw := by
  intro n
  constructor
  · rintro ⟨f,h,b⟩
    exact Nat.le_trans (weighted_lower_law f 0 h (show 0<8 by decide)) (b 0 (show 0<8 by decide))
  · intro h
    exact ⟨AnswerDesk,⟨valid_law,privacy_law⟩,fun i a=>Nat.le_trans (weighted_ceiling i a) h⟩

theorem answer_law : AnswerLaw := by
  refine ⟨⟨valid_law,privacy_law⟩,ceiling,weighted_ceiling,?_,?_⟩
  · exact fun h=>(show ¬38≤37 by decide) ((worst_law _).mp h)
  · exact fun h=>(show ¬38≤37 by decide) ((mean_law _).mp h)

end ThirtyEight
