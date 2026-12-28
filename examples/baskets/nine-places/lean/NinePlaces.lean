import ThirtyEight

/-! Placement of extra requests in a frequency-matched callback. -/
namespace NinePlaces
open RunNames LineItems BlindTables SecondPeak OneMoreBit CallSheet TwoAtTheTill FiveFaces BeforeTheTrip TheCallback QuietCall FragilePositions ThirtyEight

def rest : Row := (indices 28).drop 4
def bridges : History := [[9,0],[9,0],[9,0],[9,0],[4,6],[2,6],[2,5],[3,5],[6,10],[1,11],[6,8],[1,9],[4,14],[1,14],[1,13],[3,13],[5,18],[2,19],[5,16],[2,17],[4,22],[3,23],[4,20],[3,21],[5,26],[1,26],[1,25],[2,25]]
def forty : Nat := 40
def lateCounts : Row := [3,4,4,4,3,4,7]
def lateIndex : Row := [0,4,12,24,24,12,4,0]
def onWhich (p : Bool) (a b : Row) := if p then a else b

def Capped : Desk → Prop :=
fun f => both (Protects f) (Under f thirtyEight)

def Joint : Desk → Prop :=
fun f => both (Capped f) (AverageAtMost f thirtyEight)

def Inside : Nat → Prop :=
fun i => both (ltN zero i) (ltN i seven)

def UnitSlot : Nat → Prop :=
fun a => both (ltN zero a) (ltN a four)

def TwoMore : Nat → Nat → Nat → Nat → Bool :=
fun a b i e => orB (andB (sameN i zero) (sameN e a))
  (andB (sameN i seven) (sameN e b))

def PatternCost : Nat → Nat → Nat → Nat → Nat :=
fun a b i e => choose (TwoMore a b i e) two (CountAt LocalCall i e)

def Placed : Desk → Nat → Nat → Prop :=
fun f a b => allN (fun i => allN (fun e => implies (ltN i eight) (implies (ltN e twentyEight)
    (eqN (CountAt f i e) (PatternCost a b i e)))))

def AmongNine : Desk → Prop :=
fun f => someN (fun a => someN (fun b => both (UnitSlot a) (both (UnitSlot b) (Placed f a b))))

def SameLength : Desk → Desk → Prop :=
fun f g => allN (fun i => allN (fun e => implies (ltN i eight) (implies (ltN e twentyEight)
   (eqN (CountAt f i e) (CountAt g i e)))))

def SecondUse : Desk → Nat → Nat → Nat :=
fun f i e => ReachLevel one (Ticket f i e)

def TailPrice : Desk → Nat → Nat :=
fun f i => SumOver rest (CountAt f i)

def TailSecond : Desk → Nat → Nat :=
fun f i => SumOver rest (SecondUse f i)

def Peer : Nat → Nat :=
fun e => label (atRow bridges e) zero

def PeerEvent : Nat → Nat :=
fun e => label (atRow bridges e) one

def Bridge : Nat → Bool :=
fun e => andB (andB (lessB zero (Peer e)) (lessB (Peer e) seven))
    (andB (lessB (PeerEvent e) twentyEight)
      (andB (sameWord (Delivered zero e) (Delivered (Peer e) (PeerEvent e)))
        (sameWord (Delivered seven e) (Delivered (Opp (Peer e)) (PeerEvent e)))))

def MiddleData : Nat → Bool :=
fun i => andB (sameN (CountAt LocalCall i zero) two)
  (sameN (WeightedUses LocalCall i one) thirteen)

def DoubleAll : Desk → Prop :=
fun f => allN (fun i => implies (ltN i eight) (both (eqN (Bill f i) thirtyEight)
   (both (eqN (CountAt f i zero) two) (eqN (WeightedBill f (Extra zero) i) forty))))

def Switch : Nat → Desk :=
fun t z => chooseRow (sameN (total (Origins z)) one)
  (chooseRow (andB (lessB t twentyEight) (sameWord z (Delivered (label (Origins z) zero) t)))
    (askTwo two seven) noneR)
  (AnswerDesk z)

def AtDesk : View → Desk :=
fun w z => Switch (w (label (Origins z) zero)) z

def Resolve : Nat → Nat → View :=
fun a b i => choose (sameN i zero) a (choose (sameN i seven) b twentyEight)

def Nine : Nat → Nat → Desk :=
fun a b => AtDesk (Resolve a b)

def HighSlot : View :=
fun i => label lateIndex i

def LargeDesk : Desk :=
AtDesk HighSlot

def Target : Nat → Nat → Nat → Nat :=
fun i t e => choose (sameN e t) two (CountAt LocalCall i e)

def PerCase : Desk → Nat → Nat → Nat → Bool :=
fun f i t e => andB (Verified (Delivered i e) (Ticket f i e))
  (andB (allowed (Ticket f i e)) (sameN (CountAt f i e) (Target i t e)))

def Totals : Desk → Nat → Row :=
fun f i => mapN (fun j => measure (requested j) (Journal f i)) (indices seven)

def TableOK : Desk → Nat → Nat → Bool → Bool :=
fun f i t p => andB (belowAll twentyEight (PerCase f i t))
  (andB (sameRequest (Totals f i) (onWhich p lateCounts counts))
   (andB (sameN (Bill f i) (choose p thirtyEight (FloorAt i)))
     (sameN (WeightedBill f (Extra zero) i) (choose p forty thirtyEight))))

def RunBook : View → Bool → Prop :=
fun w p => allN (fun i => implies (ltN i eight)
    (eqB (TableOK (AtDesk w) i (w i) p) lit))

def ShortList : Nat → Bool :=
fun i => applyB (orB (sameN i zero) (sameN i seven))
    (each (indicesFromOne four) (fun t => TableOK (Switch t) i t off))
    (TableOK (Switch twentyEight) i twentyEight off)

def LongList : Nat → Bool :=
fun i => TableOK (Switch (HighSlot i)) i (HighSlot i) lit

def EndsOnly : Desk → Prop :=
fun f => allN (fun i => implies (Inside i) (eqN (Bill f i) thirtySix))

def Grid : History :=
uniteAll (indicesFromOne four)
  (fun a => mapHist (askTwo a) (indicesFromOne four))

def LogLaw : Prop :=
everyDesk (fun f => allN (fun i =>
  eqN (WeightedBill f (Extra zero) i) (addN (CountAt f i zero) (Bill f i))))

def SameWeightLaw : Prop :=
everyDesk (fun f => allN (fun i =>
  implies (Protects f) (implies (ltN i eight)
  (eqN (WeightedBill f (Extra zero) i) (WeightedBill f (Extra zero) zero)))))

def EndBillLaw : Prop :=
everyDesk (fun f => allN (fun i =>
  implies (Capped f) (implies (Extreme i) (both (eqN (Bill f i) thirtyEight)
  (both (eqN (OrdinaryUses f i zero) twentyFive) (eqN (OrdinaryUses f i one) thirteen))))))

def MiddleDataLaw : Prop :=
eqB (each (indicesFromOne seven) MiddleData) lit

def BridgeLaw : Prop :=
eqB (each rest Bridge) lit

def BaseLaw : Prop :=
allN (fun i =>
  implies (Extreme i) (both (eqN (TailPrice LocalCall i) thirtySix)
    (both (eqN (TailSecond LocalCall i) twelveN)
          (eqB (belowAll four (fun e => sameN (CountAt LocalCall i e) zero)) lit))))

def TailFloorLaw : Prop :=
everyDesk (fun f => allN (fun i =>
  implies (Capped f) (implies (Extreme i) (leN thirtySix (TailPrice f i)))))

def NoOneLaw : Prop :=
everyDesk (fun f =>
  implies (Capped f) (neN (CountAt f zero zero) one))

def DichotomyLaw : Prop :=
everyDesk (fun f =>
  implies (Capped f) (either (Joint f) (DoubleAll f)))

def InsideLaw : Prop :=
everyDesk (fun f => allN (fun i => allN (fun e =>
  implies (Joint f) (implies (Inside i) (implies (ltN e twentyEight)
   (eqN (CountAt f i e) (CountAt LocalCall i e)))))))

def NecessityLaw : Prop :=
everyDesk (fun f =>
  implies (Joint f) (AmongNine f))

def CriterionLaw : Prop :=
everyDesk (fun f =>
  implies (Capped f) (iffP (AmongNine f) (AverageAtMost f thirtyEight)))

def IffLaw : Prop :=
everyDesk (fun f =>
  implies (Capped f) (iffP (AmongNine f) (eqN (CountAt f zero zero) zero)))

def SeparatingLaw : Prop :=
everyDesk (fun f => everyDesk (fun g => allN (fun a => allN (fun b => allN (fun j => allN (fun k =>
  implies (UnitSlot a) (implies (UnitSlot b) (implies (UnitSlot j) (implies (UnitSlot k)
   (implies (Placed f a b) (implies (Placed g j k)
   (iffP (SameLength f g) (both (eqN a j) (eqN b k))))))))))))))

def FreeLaw : Prop :=
everyDesk (fun f =>
  implies (Capped f) (iffP (deny (AmongNine f)) (DoubleAll f)))

def AccessLaw : Prop :=
allMap (fun w => allN (fun i => allN (fun e =>
  implies (ltN i eight) (implies (ltN e twentyEight)
   (equalRequest (Ticket (AtDesk w) i e) (Ticket (Switch (w i)) i e))))))

def PanelsLaw : Prop :=
both (eqB (belowAll eight ShortList) lit) (eqB (belowAll eight LongList) lit)

def MenuLaw : Prop :=
allN (fun a => allN (fun b =>
  implies (UnitSlot a) (implies (UnitSlot b) (RunBook (Resolve a b) off))))

def ExtraLaw : Prop :=
RunBook HighSlot lit

def RecoveryLaw : Prop :=
allMap (fun w => allB (fun p =>
  implies (RunBook w p) (Protects (AtDesk w))))

def AttainLaw : Prop :=
allN (fun a => allN (fun b =>
  implies (UnitSlot a) (implies (UnitSlot b)
  (both (Joint (Nine a b)) (Placed (Nine a b) a b)))))

def TenthLaw : Prop :=
both (Capped LargeDesk) (both (DoubleAll LargeDesk) (deny (AmongNine LargeDesk)))

def UniquenessLaw : Prop :=
everyDesk (fun f =>
  implies (Joint f) (someN (fun a => someN (fun b => both (UnitSlot a) (both (UnitSlot b)
   (both (SameLength f (Nine a b)) (allN (fun j => allN (fun k =>
     implies (UnitSlot j) (implies (UnitSlot k) (implies (SameLength f (Nine j k))
        (both (eqN a j) (eqN b k)))))))))))))

def GridLaw : Prop :=
both (eqN (sizeOfMap Grid) nine) (allN (fun a =>
   iffP (has a (indicesFromOne four)) (UnitSlot a)))

def OnlyEndsLaw : Prop :=
everyDesk (fun f =>
  implies (Capped f) (iffP (EndsOnly f) (AmongNine f)))

def SaturationLaw : Prop :=
everyDesk (fun f => allN (fun i =>
  implies (Capped f) (implies (DoubleAll f) (implies (ltN i eight)
   (both (eqN (OrdinaryUses f i zero) twentyFive) (eqN (OrdinaryUses f i one) thirteen))))))

def ExampleLaw : Prop :=
both (eqN (CountAt LargeDesk zero zero) two)
  (both (eqN (Bill LargeDesk one) thirtyEight) (eqN (WeightedBill LargeDesk (Extra zero) one) forty))



set_option maxHeartbeats 2000000
set_option maxRecDepth 14000

private theorem first_aux (i : Nat) (t : Extreme i) : i<8 := by
  change i=0 ∨ i=7 at t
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

private theorem cost_if (k : Nat) (r : Row) :
    ReachLevel k r=(if k<r.length then 1 else 0) := by
  change (if decide (k<r.length) then 1 else 0)=_
  by_cases h : k<r.length
  · rw [decide_eq_true h,ite_eq_left h];rfl
  · rw [decide_eq_false h,ite_eq_right h];rfl

private theorem count_mono (k : Nat) (s u : Row) (h : s.length≤u.length) :
    ReachLevel k s≤ReachLevel k u := by
  rw [cost_if,cost_if]
  split <;> split <;> omega


private theorem uses (f : Desk) (i k : Nat) :
    WeightedUses f i k=ReachLevel k (Ticket f i 0)+OrdinaryUses f i k := rfl

private theorem occurrences (f : Desk) (i k : Nat) :
    OrdinaryUses f i k=SumOver Errors (fun e=>ReachLevel k (Ticket f i e)) := by
  unfold OrdinaryUses applyCost PlainLog mapHist SumOver mapN
  rw [List.map_map];rfl

private theorem cost_part (f : Desk) (i : Nat) :
    Bill f i=CountAt f i 0+(CountAt f i 1+(CountAt f i 2+(CountAt f i 3+TailPrice f i))) :=
  rfl

private theorem second_part (f : Desk) (i : Nat) :
    OrdinaryUses f i 1=SecondUse f i 0+(SecondUse f i 1+
      (SecondUse f i 2+(SecondUse f i 3+TailSecond f i))) := by
  rw [occurrences];rfl

theorem log_law : LogLaw := by
  intro f i
  unfold eqN
  rw [← show applyCost (Journal f i) total=WeightedBill f (Extra zero) i from charge_law _ _]
  change CountAt f i 0+applyCost (PlainLog f i) total=CountAt f i 0+Bill f i
  unfold applyCost PlainLog mapHist FragilePositions.Bill SumOver mapN
  rw [List.map_map];rfl

theorem same_weight_law : SameWeightLaw := by
  intro f i h a
  have t : (Journal f i).Perm (Journal f 0) := (histogram_law _).mp h.2 _ a
  exact Eq.trans (Eq.symm (charge_law f i)) (Eq.trans (paid_perm total t) (charge_law f 0))

theorem end_bill_law : EndBillLaw := by
  intro f i h t
  have hi := first_aux _ t
  have a : Bill f i≤38 := h.2 _ hi
  have b : OrdinaryUses f i 0+OrdinaryUses f i 1 ≤Bill f i := levels_law f i
  have c : 25≤OrdinaryUses f i 0 := (source_law f i h.1 t).1
  have d : 13≤OrdinaryUses f i 1 := (source_law f i h.1 t).2
  change Bill f i=38 ∧ OrdinaryUses f i 0=25 ∧ OrdinaryUses f i 1=13
  omega

theorem middle_data_law : MiddleDataLaw := by
  rfl

theorem bridge_law : BridgeLaw := by
  rfl

theorem base_law : BaseLaw := by
  intro i h
  change i=0 ∨ i=7 at h
  rcases h with rfl|rfl <;> exact ⟨rfl,rfl,rfl⟩

private theorem rest_domain (e : Nat) : e∈rest ↔ 4≤e ∧ e<28 := by
  have t : rest=(List.range 24).map (fun j=>4+j) := rfl
  rw [t,List.mem_map]
  constructor
  · rintro ⟨j,h,rfl⟩
    have a := List.mem_range.mp h
    omega
  · intro p
    exact ⟨e-4,List.mem_range.mpr (by omega),by omega⟩

private theorem sum_mono (r : Row) (a b : View) (p : ∀ e∈r, a e ≤ b e) :
    SumOver r a≤SumOver r b := by
  induction r with
  | nil => exact Nat.le_refl 0
  | cons e s ih =>
    exact Nat.add_le_add (p _ (List.mem_cons_self ..)) (ih fun i h=>p i (List.mem_cons_of_mem _ h))

theorem tail_floor_law : TailFloorLaw := by
  intro f i h t
  have d := first_aux _ t
  refine Nat.le_trans (Nat.le_of_eq (Eq.symm (base_law _ t).1)) ?_
  exact sum_mono rest _ _ (fun e g=>local_floor_law f i e h.1.1 d ((rest_domain e).mp g).2)

private theorem rigidity (r : Row) (a b : View)
    (p : ∀ e∈r, a e ≤ b e) (h : SumOver r b ≤ SumOver r a) : ∀ e∈r,a e=b e := by
  have aux (t : Row) (q : ∀ e∈t,a e≤b e) : SumOver t a≤SumOver t b := by
    induction t with
    | nil => exact Nat.le_refl 0
    | cons e t ih =>
      exact Nat.add_le_add (q e (List.mem_cons_self ..)) (ih fun i m=>q i (List.mem_cons_of_mem _ m))
  induction r with
  | nil => simp
  | cons j r ih =>
    have s := p j (List.mem_cons_self ..)
    have t : ∀ e∈r,a e≤b e := fun e m=>p e (List.mem_cons_of_mem _ m)
    have v := aux r t
    change b j+SumOver r b≤a j+SumOver r a at h
    intro e m
    rcases List.mem_cons.mp m with u|u
    · subst e;omega
    · exact ih t (by omega) e u


private theorem mid_data (i : Nat) (g : Inside i) :
    CountAt LocalCall i 0=2 ∧ WeightedUses LocalCall i 1=13 := by
  change 0<i ∧ i<7 at g
  have m : i∈indicesFromOne 7 := by
    have w : i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
    rcases w with e|e|e|e|e|e <;> subst i <;> decide
  have p : each (indicesFromOne 7) MiddleData=true := middle_data_law
  have q : MiddleData i=true := List.all_eq_true.mp p _ m
  unfold MiddleData andB sameN at q
  rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at q
  exact q

private theorem through {f : Desk} {i k : Nat} (h : Capped f) (a : i<8) :
    WeightedUses f i k=WeightedUses f 0 k :=
  Eq.trans (threshold_law f i k h.1.2 a)
    (Eq.symm (threshold_law f 0 k h.1.2 (show 0<8 by decide)))

private theorem bridge_witness (i e : Nat) (h : Extreme i) (a : e∈rest) :
    ∃ j b, Inside j ∧ b<28 ∧ Delivered i e=Delivered j b := by
  have t : each rest Bridge=true := bridge_law
  have q : Bridge e=true := List.all_eq_true.mp t e a
  unfold Bridge andB lessB sameWord at q
  simp only [Bool.and_eq_true,decide_eq_true_eq] at q
  obtain ⟨⟨u,w⟩,b,r,s⟩ := q
  change i=0 ∨ i=7 at h
  rcases h with rfl|rfl
  · exact ⟨Peer e,PeerEvent e,⟨u,w⟩,b,eq_of_beq r⟩
  · have c : 0<Peer e := u
    have d : Peer e<7 := w
    exact ⟨Opp (Peer e),PeerEvent e,show 0<7-Peer e ∧ 7-Peer e<7 by omega,b,eq_of_beq s⟩

private theorem mid_second (f : Desk) (h : Capped f) (single : CountAt f 0 0≤1)
    (i e : Nat) (g : Inside i) (u : e<28) :
    SecondUse f i e=SecondUse LocalCall i e := by
  have a : i<8 := by change 0<i ∧ i<7 at g;omega
  have t : OrdinaryUses f 0 1=13 := (end_bill_law f 0 h (Or.inl rfl)).2.2
  have w : WeightedUses f i 1=13 := by
    rw [through h a, uses,t,cost_if]
    have v : (Ticket f 0 0).length≤1 := single
    rw [ite_eq_right (by omega)]
  have r : WeightedUses LocalCall i 1=13 := (mid_data _ g).2
  let l := 0::Errors
  have ok : ∀ k∈l,k<28 := by
    intro k m;rcases List.mem_cons.mp m with rfl|d
    · decide
    · exact List.mem_range.mp d
  have counted (d : Desk) : WeightedUses d i 1=SumOver l (SecondUse d i) := by
    rw [uses,occurrences];rfl
  rw [counted] at w r
  have m : ∀ j∈l, SecondUse LocalCall i j≤SecondUse f i j :=
    fun j v=>count_mono 1 (Ticket LocalCall i j) (Ticket f i j)
      (local_floor_law _ _ _ h.1.1 a (ok _ v))
  exact (rigidity l _ _ m (by omega) e (List.mem_cons_of_mem _ (List.mem_range.mpr u))).symm

private theorem tail_seconds {f : Desk} (h : Capped f) (single : CountAt f 0 0≤1)
    (i : Nat) (g : Extreme i) : TailSecond f i=12 := by
  refine Eq.trans ?_ (base_law i g).2.1
  unfold TailSecond SumOver mapN
  apply congrArg mass
  apply List.map_congr_left
  intro e t
  obtain ⟨j,b,u,m,r⟩ := bridge_witness i e g t
  have a := mid_second f h single j b u m
  unfold SecondUse Ticket at a ⊢
  rw [r]; exact a

private theorem level_two (f : Desk) (i e : Nat) :
    SecondUse f i e=(if 1<CountAt f i e then 1 else 0) :=
  cost_if 1 (Ticket f i e)

private theorem small_slot {f : Desk} (h : Capped f) (s : CountAt f 0 0≤1)
    (i : Nat) (v : Extreme i) :
    (CountAt f i 0=2 ∧ CountAt f i 1=0 ∧ CountAt f i 2=0 ∧ CountAt f i 3=0) ∨
    (CountAt f i 0=0 ∧ CountAt f i 1=2 ∧ CountAt f i 2=0 ∧ CountAt f i 3=0) ∨
    (CountAt f i 0=0 ∧ CountAt f i 1=0 ∧ CountAt f i 2=2 ∧ CountAt f i 3=0) ∨
    (CountAt f i 0=0 ∧ CountAt f i 1=0 ∧ CountAt f i 2=0 ∧ CountAt f i 3=2) := by
  have a : OrdinaryUses f i 1=13 := (end_bill_law f i h v).2.2
  have b : Bill f i=38 := (end_bill_law f i h v).1
  have c : 36≤TailPrice f i := tail_floor_law _ _ h v
  rw [cost_part] at b
  rw [second_part,tail_seconds h s i v,level_two,level_two,level_two,level_two] at a
  split at a <;> split at a <;> split at a <;> split at a <;> omega

theorem no_one_law : NoOneLaw := by
  intro f h eq
  change CountAt f 0 0=1 at eq
  have s := small_slot h (by omega) 0 (Or.inl rfl)
  omega

private theorem heavy {f : Desk} (h : Capped f) (d : CountAt f 0 0=2) : DoubleAll f := by
  intro i a
  have hi : i<8 := a
  have c : Bill f i≤38 := h.2 _ a
  have t : Bill f 0=38 := (end_bill_law f 0 h (Or.inl rfl)).1
  have w : WeightedBill f (Extra 0) i=WeightedBill f (Extra 0) 0 := same_weight_law _ _ h.1 a
  have y : WeightedBill f (Extra 0) 0=40 := by
    have k : WeightedBill f (Extra 0) 0=CountAt f 0 0+Bill f 0 := log_law f 0
    omega
  have g : WeightedBill f (Extra 0) i=CountAt f i 0+Bill f i := log_law f i
  have p : 25≤OrdinaryUses f i 0 ∧ 13≤OrdinaryUses f i 1 := by
    have c1 := through (k:=0) h hi
    have c2 := through (k:=1) h hi
    have u : OrdinaryUses f 0 0=25 := (end_bill_law f 0 h (Or.inl rfl)).2.1
    have v : OrdinaryUses f 0 1=13 := (end_bill_law f 0 h (Or.inl rfl)).2.2
    have len : (Ticket f 0 0).length=2 := d
    rw [uses,uses,cost_if,cost_if,len,u] at c1
    rw [uses,uses,cost_if,cost_if,len,v] at c2
    rw [ite_eq_left (show 0<2 by decide)] at c1
    rw [ite_eq_left (show 1<2 by decide)] at c2
    split at c1 <;> split at c2 <;> omega
  have b : OrdinaryUses f i 0+OrdinaryUses f i 1≤Bill f i := levels_law _ _
  change Bill f i=38 ∧ CountAt f i 0=2 ∧ WeightedBill f (Extra 0) i=40
  omega

theorem dichotomy_law : DichotomyLaw := by
  intro f h
  have t : Bill f 0=38 := (end_bill_law f 0 h (Or.inl rfl)).1
  have v : CountAt f 0 0≤2 := by
    have a : 36≤TailPrice f 0 := tail_floor_law _ _ h (Or.inl rfl)
    rw [cost_part] at t;omega
  have q : CountAt f 0 0≠1 := no_one_law _ h
  by_cases g : CountAt f 0 0=2
  · exact Or.inr (heavy h g)
  left
  refine ⟨h,?_⟩
  intro i a
  have y : WeightedBill f (Extra 0) 0=CountAt f 0 0+Bill f 0 := log_law _ _
  have w : WeightedBill f (Extra 0) i=WeightedBill f (Extra 0) 0 := same_weight_law _ _ h.1 a
  change WeightedBill f (Extra 0) i≤38
  omega

theorem inside_law : InsideLaw := by
  intro f i e h g a
  have b : i<8 := by change 0<i ∧ i<7 at g;omega
  have u : 2≤CountAt f i 0 := Nat.le_trans (Nat.le_of_eq (mid_data i g).1.symm)
    (local_floor_law _ _ _ h.1.1.1 b (show 0<28 by decide))
  have z : WeightedBill f (Extra 0) i≤38 := h.2 _ b
  have k : WeightedBill f (Extra 0) i=CountAt f i 0+Bill f i := log_law _ _
  have min : Bill LocalCall i=36 := thirty_six_law.2.1 _ b
  have v : Bill f i≤Bill LocalCall i := by omega
  have s : ∀ j∈Errors,CountAt LocalCall i j≤CountAt f i j :=
    fun j t=>local_floor_law _ _ _ h.1.1.1 b (List.mem_range.mp t)
  exact (rigidity Errors _ _ s v e (List.mem_range.mpr a)).symm

private theorem routine {f : Desk} (h : Joint f) (i e : Nat) (g : Extreme i) (a : e∈rest) :
    CountAt f i e=CountAt LocalCall i e := by
  obtain ⟨j,b,u,m,r⟩ := bridge_witness i e g a
  have t := inside_law f j b h u m
  unfold CountAt at t ⊢
  rw [r]
  exact t

private theorem spare (f : Desk) (h : Joint f) (i : Nat) (g : Extreme i) :
    CountAt f i 0=0 := by
  have a : Bill f i=38 := (end_bill_law f i h.1 g).1
  have b : WeightedBill f (Extra 0) i≤38 := h.2 _ (first_aux _ g)
  have t : WeightedBill f (Extra 0) i=CountAt f i 0+Bill f i := log_law _ _
  omega

private theorem slot (f : Desk) (h : Joint f) (i : Nat) (g : Extreme i) :
    ∃ a,UnitSlot a ∧ ∀ e,e<28 →
      CountAt f i e=(if e=a then 2 else CountAt LocalCall i e) := by
  have t := spare f h i g
  have z := spare f h 0 (Or.inl rfl)
  have s := small_slot h.1 (by omega) i g
  have valid : ∃ a,UnitSlot a ∧ ∀ e,e<4 → CountAt f i e=(if e=a then 2 else 0) := by
    rcases s with q|q|q|q
    · omega
    · refine ⟨1,show 0<1 ∧ 1<4 by decide,?_⟩
      intro e b
      have a : e=0 ∨ e=1 ∨ e=2 ∨ e=3 := by omega
      rcases a with rfl|rfl|rfl|rfl <;> simp <;> omega
    · refine ⟨2,show 0<2 ∧ 2<4 by decide,?_⟩
      intro e b
      have a : e=0 ∨ e=1 ∨ e=2 ∨ e=3 := by omega
      rcases a with rfl|rfl|rfl|rfl <;> simp <;> omega
    · refine ⟨3,show 0<3 ∧ 3<4 by decide,?_⟩
      intro e b
      have a : e=0 ∨ e=1 ∨ e=2 ∨ e=3 := by omega
      rcases a with rfl|rfl|rfl|rfl <;> simp <;> omega
  obtain ⟨a,ha,r⟩ := valid
  refine ⟨a,ha,?_⟩
  intro e b
  by_cases c : e<4
  · have u := (base_law i g).2.2
    have l : CountAt LocalCall i e=0 := of_decide_eq_true (show decide (CountAt LocalCall i e=0)=true from
      List.all_eq_true.mp u e (List.mem_range.mpr c))
    rw [l];exact r e c
  · have d : a<4 := ha.2
    rw [ite_eq_right (by omega)]
    exact routine h i e g ((rest_domain e).mpr (by omega))

private theorem left_code (a b e n : Nat) :
    choose (TwoMore a b 0 e) two n=if e=a then 2 else n := by
  unfold choose TwoMore andB orB sameN zero seven two
  by_cases h : e=a <;> simp [h]

private theorem right_code (a b e n : Nat) :
    choose (TwoMore a b 7 e) two n=if e=b then 2 else n := by
  unfold choose TwoMore andB orB sameN zero seven two
  by_cases h : e=b <;> simp [h]

private theorem mid_code (a b i e n : Nat) (q : i≠0) (p : i≠7) :
    choose (TwoMore a b i e) two n=n := by
  simp [choose,TwoMore,andB,orB,sameN,zero,seven,q,p]

theorem necessity_law : NecessityLaw := by
  intro f h
  obtain ⟨a,b,c⟩ := slot f h 0 (Or.inl rfl)
  obtain ⟨u,v,w⟩ := slot f h 7 (Or.inr rfl)
  refine ⟨a,u,b,v,?_⟩
  intro i e g s
  have hi : i<8 := g
  unfold eqN PatternCost
  by_cases q : i=0
  · subst i
    rw [left_code];exact c e s
  by_cases p : i=7
  · subst i
    rw [right_code];exact w e s
  rw [mid_code _ _ _ _ _ q p]
  exact inside_law _ _ _ h (show 0<i ∧ i<7 by omega) s

private theorem first_free {f : Desk} (h : AmongNine f) : CountAt f 0 0=0 := by
  obtain ⟨a,b,p,_,s⟩ := h
  have u := s 0 0 (show 0<8 by decide) (show 0<28 by decide)
  have d : 0<a := p.1
  change CountAt f 0 0=PatternCost a b 0 0 at u
  rw [u]
  have z : sameN 0 a=false := decide_eq_false (show 0≠a by omega)
  unfold PatternCost TwoMore
  rw [z]
  rfl

theorem criterion_law : CriterionLaw := by
  intro f h
  constructor
  · intro g
    rcases dichotomy_law _ h with p|p
    · exact p.2
    · have v : CountAt f 0 0=2 := (p 0 (show 0<8 by decide)).2.1
      have x := first_free g
      omega
  · intro p;exact necessity_law _ ⟨h,p⟩

theorem iff_law : IffLaw := by
  intro f h
  constructor
  · exact first_free
  · intro z
    rcases dichotomy_law _ h with p|p
    · exact necessity_law _ p
    · have v : CountAt f 0 0=2 := (p 0 (show 0<8 by decide)).2.1
      change CountAt f 0 0=0 at z
      omega

theorem free_law : FreeLaw := by
  intro f h
  constructor
  · intro n
    exact (dichotomy_law _ h).resolve_left (fun g=>n (necessity_law f g))
  · intro d n
    have v : CountAt f 0 0=2 := (d 0 (show 0<8 by decide)).2.1
    have x := first_free n
    omega

private theorem compareAt {f g : Desk} {a b j k : Nat}
    (h : Placed f a b) (p : Placed g j k) (t : SameLength f g)
    (i e : Nat) (hi : i<8) (he : e<28) :
    PatternCost a b i e=PatternCost j k i e :=
  Eq.trans (Eq.symm (h _ _ hi he)) (Eq.trans (t _ _ hi he) (p _ _ hi he))

private theorem blank_head (i e : Nat) (h : Extreme i) (p : e<4) :
    CountAt LocalCall i e=0 := by
  have a := (base_law i h).2.2
  exact of_decide_eq_true (show decide (CountAt LocalCall i e=0)=true from
    List.all_eq_true.mp a e (List.mem_range.mpr p))

theorem separating_law : SeparatingLaw := by
  intro f g a b j k u v _ _ h p
  constructor
  · intro t
    have l : a<4 := u.2
    have r : b<4 := v.2
    have s := compareAt h p t 0 a (by decide) (by omega)
    have w := compareAt h p t 7 b (by decide) (by omega)
    unfold PatternCost at s w
    rw [left_code,left_code,blank_head 0 a (Or.inl rfl) l] at s
    rw [right_code,right_code,blank_head 7 b (Or.inr rfl) r] at w
    change a=j ∧ b=k
    rw [ite_eq_left (Eq.refl a)] at s
    rw [ite_eq_left (Eq.refl b)] at w
    split at s <;> split at w <;> omega
  · rintro ⟨e,w⟩
    change a=j at e
    change b=k at w
    subst j k
    exact fun i x hi v=>Eq.trans (h _ _ hi v) (Eq.symm (p _ _ hi v))

set_option maxHeartbeats 4000000
private theorem short_0 : ShortList 0=true := by rfl
private theorem long_0 : LongList 0=true := by rfl
private theorem short_1 : ShortList 1=true := by rfl
private theorem long_1 : LongList 1=true := by rfl
private theorem short_2 : ShortList 2=true := by rfl
private theorem long_2 : LongList 2=true := by rfl
private theorem short_3 : ShortList 3=true := by rfl
private theorem long_3 : LongList 3=true := by rfl
private theorem short_4 : ShortList 4=true := by rfl
private theorem long_4 : LongList 4=true := by rfl
private theorem short_5 : ShortList 5=true := by rfl
private theorem long_5 : LongList 5=true := by rfl
private theorem short_6 : ShortList 6=true := by rfl
private theorem long_6 : LongList 6=true := by rfl
private theorem short_7 : ShortList 7=true := by rfl
private theorem long_7 : LongList 7=true := by rfl

theorem panels_law : PanelsLaw := by
  constructor
  · change (List.all [0,1,2,3,4,5,6,7] ShortList)=true
    simp only [List.all_cons,short_0,short_1,short_2,short_3,short_4,short_5,short_6,short_7]
    rfl
  · change (List.all [0,1,2,3,4,5,6,7] LongList)=true
    simp only [List.all_cons,long_0,long_1,long_2,long_3,long_4,long_5,long_6,long_7]
    rfl

private theorem alone (s : Row) (i : Nat) (h : i∈s) (p : s.length=1) : label s 0=i := by
  cases s with
  | nil => simp at h
  | cons a t => cases t <;> simp_all [label] <;> first | rfl | exact h.symm

theorem access_law : AccessLaw := by
  intro w i e a b
  have g := ((meaning_law (Delivered i e) i).mp (trace_law i e a b).1).2
  unfold Ticket AtDesk Switch chooseRow equalRequest
  cases h : sameN (total (Origins (Delivered i e))) one with
  | false => rfl
  | true =>
    have p : label (Origins (Delivered i e)) zero=i := alone _ i g
      (show (Origins (Delivered i e)).length=1 from of_decide_eq_true h)
    rw [p]

private theorem copy_table (w : View) (i : Nat) (hi : i<8) (p : Bool)
    (h : TableOK (Switch (w i)) i (w i) p=true) : TableOK (AtDesk w) i (w i) p=true := by
  let f:=AtDesk w
  let g:=Switch (w i)
  have t (e : Nat) (u : e<28) : Ticket f i e=Ticket g i e := access_law _ _ _ hi u
  have a : PlainLog f i=PlainLog g i := by
    apply List.map_congr_left
    intro e u;exact t e (List.mem_range.mp u)
  have r : Journal f i=Journal g i := by unfold Journal;rw [a,t zero (by decide)]
  have v : Totals f i=Totals g i := by unfold Totals;rw [r]
  have b : Bill f i=Bill g i := by
    unfold FragilePositions.Bill SumOver mapN
    apply congrArg mass
    apply List.map_congr_left
    intro e u
    exact congrArg total (t e (List.mem_range.mp u))
  have z : WeightedBill f (Extra zero) i=WeightedBill g (Extra zero) i :=
    Eq.trans (Eq.symm (charge_law _ _)) (Eq.trans (congrArg (fun l=>applyCost l total) r)
      (charge_law _ _))
  have o : belowAll twentyEight (PerCase g i (w i))=true := (Bool.and_eq_true _ _).mp h |>.1
  have x : belowAll twentyEight (PerCase f i (w i))=true := by
    apply List.all_eq_true.mpr
    intro e u
    have y : CountAt f i e=CountAt g i e := congrArg total (t e (List.mem_range.mp u))
    unfold PerCase
    rw [t e (List.mem_range.mp u),y]
    exact List.all_eq_true.mp o e u
  change TableOK f i (w i) p=true
  unfold TableOK
  rw [v,b,z]
  exact (Bool.and_eq_true _ _).mpr ⟨x,((Bool.and_eq_true _ _).mp h).2⟩

private theorem slot_works (t i : Nat) (p : UnitSlot t)
    (q : each (indicesFromOne four) (fun k=>TableOK (Switch k) i k off)=true) :
    TableOK (Switch t) i t off=true := by
  have v : 0<t ∧ t<4 := p
  have w : t=1 ∨ t=2 ∨ t=3 := by omega
  exact List.all_eq_true.mp q t (by rcases w with rfl|rfl|rfl <;> decide)

theorem menu_law : MenuLaw := by
  intro a b ha hb i hi
  have u : i<8 := hi
  have p : belowAll 8 ShortList=true := panels_law.1
  have q : ShortList i=true := List.all_eq_true.mp p i (List.mem_range.mpr u)
  apply copy_table _ _ u
  by_cases v : i=0
  · subst i;exact slot_works _ 0 ha q
  by_cases g : i=7
  · subst i;exact slot_works _ 7 hb q
  have r : Resolve a b i=twentyEight := by simp [Resolve,choose,sameN,zero,seven,v,g]
  rw [r]
  unfold ShortList applyB at q
  have s : orB (sameN i zero) (sameN i seven)=false := by simp [orB,sameN,zero,seven,v,g]
  rw [s] at q
  exact q

theorem extra_law : ExtraLaw := by
  intro i hi
  have p : belowAll 8 LongList=true := panels_law.2
  exact copy_table _ _ hi _ (List.all_eq_true.mp p i (List.mem_range.mpr hi))

private theorem cases_ok {w : View} {p : Bool} (h : RunBook w p) {i : Nat} (a : i<8) :
    belowAll twentyEight (PerCase (AtDesk w) i (w i))=true ∧
    Totals (AtDesk w) i=onWhich p lateCounts counts ∧
    Bill (AtDesk w) i=choose p thirtyEight (FloorAt i) ∧
    WeightedBill (AtDesk w) (Extra zero) i=choose p forty thirtyEight := by
  have t : TableOK (AtDesk w) i (w i) p=true := h i a
  unfold TableOK andB sameN sameRequest at t
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at t
  exact ⟨t.1,eq_of_beq t.2.1,t.2.2⟩

private theorem event_ok {w : View} {p : Bool} (h : RunBook w p) {i e : Nat} (a : i<8) (b : e<28) :
    WorksAt (Delivered i e) (Ticket (AtDesk w) i e) ∧ Ticket (AtDesk w) i e∈schedule ∧
    CountAt (AtDesk w) i e=Target i (w i) e := by
  have d : PerCase (AtDesk w) i (w i) e=true :=
    List.all_eq_true.mp (cases_ok h a).1 _ (List.mem_range.mpr b)
  unfold PerCase Verified andB sameN at d
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at d
  refine ⟨⟨?_,(decision_law _ _).mp d.1.2⟩,List.contains_iff_mem.mp d.2.1,d.2.2⟩
  intro j u
  exact (show 1≤j ∧ j≤7 from of_decide_eq_true (List.all_eq_true.mp d.1.1 j u))

private theorem menu_index (s : Row) (h : s∈schedule) : ∃ j,j<7 ∧ requested j=s := by
  have e : schedule = (indices 7).map requested := rfl
  rw [e] at h
  obtain ⟨j,g,p⟩ := List.mem_map.mp h
  exact ⟨j,List.mem_range.mp g,p⟩


private theorem all_listed {w : View} {p : Bool} (h : RunBook w p) {i : Nat} (a : i<8)
    (s : Row) (r : s∈Journal (AtDesk w) i) : s∈schedule := by
  rcases List.mem_cons.mp r with t|t
  · rw [t]
    exact (event_ok h a (show 0<28 by decide)).2.1
  · obtain ⟨e,u,rfl⟩ := List.mem_map.mp t
    exact (event_ok h a (List.mem_range.mp u)).2.1

private theorem here {w : View} {p : Bool} (h : RunBook w p) {i : Nat} (a : i<8)
    (j : Nat) (b : j<7) :
    measure (requested j) (Journal (AtDesk w) i)=label (onWhich p lateCounts counts) j := by
  rw [← (cases_ok h a).2.1]
  unfold Totals mapN label indices seven
  simp [b]

theorem recovery_law : RecoveryLaw := by
  intro w p h
  refine ⟨fun _ _ a b=>(event_ok h a b).1,(histogram_law _).mpr ?_⟩
  intro i hi
  apply List.perm_iff_count.mpr
  intro s
  by_cases v : s∈schedule
  · obtain ⟨j,b,rfl⟩ := menu_index _ v
    exact (here h hi j b).trans (here h (show 0<8 by decide) j b).symm
  · exact (List.count_eq_zero.mpr (fun t=>v (all_listed h hi _ t))).trans
      (List.count_eq_zero.mpr (fun t=>v (all_listed h (show 0<8 by decide) _ t))).symm

private theorem match_target {a b i e : Nat} (_u : i<8) (v : e<28) :
    Target i (Resolve a b i) e=PatternCost a b i e := by
  unfold Target PatternCost
  by_cases t : i=0
  · subst i
    rw [left_code]
    simp [Resolve,choose,sameN,zero,two]
  by_cases t' : i=7
  · subst i
    rw [right_code]
    simp [Resolve,choose,sameN,zero,seven,two]
  rw [mid_code _ _ _ _ _ t t']
  have x : Resolve a b i=twentyEight := by simp [Resolve,choose,sameN,zero,seven,t,t']
  rw [x,show sameN e twentyEight=false from decide_eq_false (show e≠28 by omega)]
  rfl

theorem attain_law : AttainLaw := by
  intro a b p q
  have h := menu_law _ _ p q
  refine ⟨⟨⟨recovery_law _ _ h,?_⟩,?_⟩,?_⟩
  · intro i u
    have r : Bill (Nine a b) i=FloorAt i := (cases_ok h u).2.2.1
    change Bill (Nine a b) i≤38
    rw [r]
    unfold FloorAt choose thirtySix thirtyEight;split <;> decide
  · intro i u;exact Nat.le_of_eq (cases_ok h u).2.2.2
  · intro i e u v
    exact (event_ok h u v).2.2.trans (match_target u v)

theorem tenth_law : TenthLaw := by
  have d := recovery_law _ _ extra_law
  have p : Capped LargeDesk :=
    ⟨d,fun i h=>Nat.le_of_eq (cases_ok extra_law h).2.2.1⟩
  have u : DoubleAll LargeDesk := by
    intro i h
    have g : Bill LargeDesk i=38 := (cases_ok extra_law h).2.2.1
    have k : WeightedBill LargeDesk (Extra 0) i=40 := (cases_ok extra_law h).2.2.2
    have z : WeightedBill LargeDesk (Extra 0) i=CountAt LargeDesk i 0+Bill LargeDesk i :=
      log_law _ _
    exact ⟨g,show CountAt LargeDesk i 0=2 by omega,k⟩
  exact ⟨p,u,(free_law _ p).mpr u⟩

theorem uniqueness_law : UniquenessLaw := by
  intro f h
  obtain ⟨a,b,p,q,t⟩ := necessity_law _ h
  have x := (attain_law a b p q).2
  refine ⟨a,b,p,q,(separating_law _ _ _ _ _ _ p q p q t x).mpr ⟨rfl,rfl⟩,?_⟩
  intro j k u v e
  exact (separating_law _ _ _ _ _ _ p q u v t (attain_law _ _ u v).2).mp e

theorem grid_law : GridLaw := by
  refine ⟨rfl,?_⟩
  intro a
  change a∈[1,2,3] ↔ 0<a ∧ a<4
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem only_ends_law : OnlyEndsLaw := by
  intro f h
  constructor
  · intro g
    rcases dichotomy_law _ h with p|p
    · exact necessity_law _ p
    · have a : Bill f 1=36 := g 1 (show 0<1 ∧ 1<7 by decide)
      have b : Bill f 1=38 := (p 1 (show 1<8 by decide)).1
      omega
  · intro g i d
    have k : 0<i ∧ i<7 := d
    have s : Joint f := ⟨h,(criterion_law _ h).mp g⟩
    have ci : CountAt f i 0=2 := Eq.trans (inside_law _ _ _ s d (show 0<28 by decide))
      (mid_data _ d).1
    have a : i<8 := by omega
    have x : WeightedBill f (Extra 0) i=CountAt f i 0+Bill f i := log_law _ _
    have y : WeightedBill f (Extra 0) i≤38 := s.2 _ a
    have z : 38≤WeightedBill f (Extra 0) i := weighted_lower_law _ _ h.1 a
    change Bill f i=36;omega

theorem saturation_law : SaturationLaw := by
  intro f i h d hi
  have a (k : Nat) : OrdinaryUses f i k=OrdinaryUses f 0 k := by
    have t := through (k:=k) h (show i<8 from hi)
    have x : (Ticket f i 0).length=2 := (d _ hi).2.1
    have y : (Ticket f 0 0).length=2 := (d 0 (show 0<8 by decide)).2.1
    rw [uses,uses,cost_if,cost_if,x,y] at t
    exact Nat.add_left_cancel t
  have t := (end_bill_law f 0 h (Or.inl rfl)).2
  exact ⟨(a _).trans t.1,(a _).trans t.2⟩

theorem example_law : ExampleLaw := by
  exact ⟨(tenth_law.2.1 _ (show 0<8 by decide)).2.1,
    (tenth_law.2.1 _ (show 1<8 by decide)).1,(tenth_law.2.1 _ (show 1<8 by decide)).2.2⟩

end NinePlaces
