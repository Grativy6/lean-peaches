import FiveFaces

/-! A check sent from the source versus a check inferred from damaged replies. -/
namespace BeforeTheTrip
open RunNames LineItems BlindTables SecondPeak OneMoreBit CallSheet TwoAtTheTill FiveFaces

abbrev Bits := List Bool
abbrev Batch := List Bits
abbrev Codes := Nat → Bits
abbrev Judge := Bits → Nat
abbrev Remap := Bits → Bits
abbrev Lamp := Nat → Bool
def allWords (p : Bits → Prop) := ∀ x, p x
def allCodes (p : Codes → Prop) := ∀ c, p c
def allJudges (p : Judge → Prop) := ∀ f, p f
def someJudge (p : Judge → Prop) := ∃ f, p f
def allRemaps (p : Remap → Prop) := ∀ f, p f
def allLamps (p : Lamp → Prop) := ∀ f, p f
def addBit (b : Bool) (x : Bits) := b::x
def width (x : Bits) := x.length
def cards (v : Batch) := v.length
def memberB (z : Bits) (v : Batch) := z ∈ v
def onceB (v : Batch) := v.Nodup
def presentB (v : Batch) (p : Bits → Bool) := v.filter p
def collectB (r : Row) (f : Nat → Batch) := r.flatMap f
def readQ (r : Row) (f : Nat → Bool) := r.map f
def findId (r : Row) (p : Nat → Bool) := ((r.find? p).map Nat.succ).getD 0
def timesN (x y : Nat) := x*y
def tailAt : Nat → Bits → Bits
  | _, [] => []
  | 0, _::x => x
  | k+1, b::x => b::tailAt k x
def atB (x : Bits) (j : Nat) := x[j]?.getD false
def mismatch : Bits → Bits → Nat
  | b::x,c::y => (if b=c then 0 else 1) + mismatch x y
  | _,_ => 0
def surround : Bits → Nat → Batch
  | x,0 => [x]
  | [],_+1 => []
  | b::x,k+1 => (surround x (k+1)).map (List.cons b) ++
                  (surround x k).map (List.cons (!b))
def binom : Nat → Nat → Nat
  | _,0 => 1
  | 0,_+1 => 0
  | n+1,k+1 => binom n (k+1) + binom n k
def bookA : Bits := [false,false,true,true,true,true,false]
def bookD : Bits := [false,true,true,false,true,false,false]
def found : Bits := [false,true,true,false,true,true,false]
def twentyOne : Nat := 21
def twentyFour : Nat := 24
def fiftySix : Nat := 56

def AtMostOne : Bits → Bits → Bool :=
fun x z => andB (sameN (width x) (width z)) (lessB (mismatch x z) two)

def Separated : Row → Codes → Nat → Nat → Prop :=
fun u c n d => both (differentKeys u) (both
  (allN (fun i => implies (has i u) (eqN (width (c i)) n)))
  (allN (fun i => allN (fun j => implies (has i u) (implies (has j u)
    (implies (neN i j) (leN d (mismatch (c i) (c j)))))))))

def KeepOne : Row → Codes → Judge → Prop :=
fun u c f => allN (fun i => allWords (fun z =>
  implies (has i u) (implies (eqB (AtMostOne (c i) z) lit)
    (eqN (f z) (successor i)))))

def Nearest : Row → Codes → Judge :=
fun u c z => findId u (fun j => AtMostOne (c j) z)

def Wrong : Judge → Nat → Bits → Bool :=
fun f i z => andB (notB (sameN (f z) zero)) (notB (sameN (f z) (successor i)))

def WrongSet : Codes → Nat → Nat → Judge → Batch :=
fun c i k f => presentB (surround (c i) k) (Wrong f i)

def Mistakes : Codes → Nat → Nat → Judge → Nat :=
fun c i k f => cards (WrongSet c i k f)

def Reach : Bits → Batch :=
fun y => surround y one

def Shadows : Row → Codes → Nat → Nat → Batch :=
fun u c i k => presentB (collectB u (fun j => Reach (c j)))
   (fun z => sameN (mismatch (c i) z) k)

def Neighbors : Row → Codes → Nat → Nat → Nat :=
fun u c i d => countIf u (fun j => sameN (mismatch (c i) (c j)) d)

def Price : Row → Codes → Nat → Nat → Nat :=
fun u c i d => timesN d (Neighbors u c i d)

def MinimumAt : Row → Codes → Nat → Nat → Nat → Prop :=
fun u c i k a => both (KeepOne u c (Nearest u c))
  (both (eqN (Mistakes c i k (Nearest u c)) a)
    (allJudges (fun f => implies (KeepOne u c f) (leN a (Mistakes c i k f)))))

def DeleteOne : Codes → Nat → Codes :=
fun c a j => tailAt a (c j)

def Disagrees : Bits → Bits → Nat → Nat :=
fun x y a => Digit (notB (sameBool (atB x a) (atB y a)))

def SumOver : Row → (Nat → Nat) → Nat :=
fun r f => mass (mapN f r)

def DeletionCost : Row → Codes → Nat → Nat → Nat → Nat :=
fun u c i n d => SumOver (indices n) (fun a =>
  Price u (DeleteOne c a) i (minus d one))

def Plain : Row → Codes :=
fun r i => readQ r (fun a => Answer a i)

def Tagged : Row → Lamp → Codes :=
fun r b i => addBit (b i) (Plain r i)

def CleanGap : Nat → Nat → Nat :=
fun i j => choose (sameN i j) zero (choose (sameN i (Opp j)) eight four)

def ShortGap : Nat → Nat → Nat → Nat :=
fun h i j => minus (CleanGap i j) (Digit (notB (sameBool (Answer h i) (Answer h j))))

def StepOK : Nat → Nat → Nat → Bool :=
fun h i j => orB (sameN i j) (sameN (ShortGap h i j) three)

def Walk : Nat → Nat → Bool :=
fun h i => anyBelow eight (fun a => anyBelow eight (fun j =>
  andB (StepOK h zero a) (andB (StepOK h a j) (StepOK h j i))))

def Stats : Nat → Nat → Bool :=
fun h i => andB (sameN (countIf Universe (fun j => sameN (ShortGap h i j) three)) three)
   (sameN (countIf Universe (fun j => sameN (CleanGap i j) four)) six)

def MatchLamp : Nat → Lamp → Prop :=
fun h b => allN (fun i => implies (ltN i eight)
  (eqB (sameBool (b i) (Answer h i)) (sameBool (b zero) (Answer h zero))))

def Trade : Row → Nat → Nat → Nat → Nat → Prop :=
fun r i k a m => both (MinimumAt Universe (Plain r) i k a)
  (eqN (cards (surround (Plain r i) k)) m)

def Late : Remap → Judge → Judge :=
fun g f z => f (g z)

def Recheck : Remap :=
fun z => addBit (notB (sameBool (atB z four)
  (notB (sameBool (atB z two) (atB z one))))) z

def Protected : Codes :=
Plain (push one sample)

def Counter : Bits → Nat :=
Nearest Universe Protected

def StopTwo : Row → Codes → Judge → Prop :=
fun u c f => allN (fun i => allWords (fun z => implies (has i u)
    (implies (memberB z (surround (c i) two)) (eqN (f z) zero))))

def Possible : Row → Codes → Prop :=
fun u c => someJudge (fun f => both (KeepOne u c f) (StopTwo u c f))

def SymmetricLaw : Prop :=
allWords (fun x => allWords (fun y =>
  eqN (mismatch x y) (mismatch y x)))

def TriangleLaw : Prop :=
allWords (fun x => allWords (fun y => allWords (fun z =>
  implies (eqN (width x) (width y)) (implies (eqN (width y) (width z))
    (leN (mismatch x z) (addN (mismatch x y) (mismatch y z)))))))

def LayerLaw : Prop :=
allWords (fun x => allN (fun k => allWords (fun z =>
  iffP (memberB z (surround x k)) (both (eqN (width z) (width x)) (eqN (mismatch x z) k)))))

def LayerSizeLaw : Prop :=
allWords (fun x => allN (fun k =>
  both (onceB (surround x k)) (eqN (cards (surround x k)) (binom (width x) k))))

def DisjointLaw : Prop :=
allRows (fun u => allCodes (fun c => allN (fun n => allN (fun d => allN (fun i => allN (fun j => allWords (fun z =>
  implies (Separated u c n d) (implies (leN three d) (implies (has i u) (implies (has j u)
  (implies (eqB (AtMostOne (c i) z) lit) (implies (eqB (AtMostOne (c j) z) lit) (eqN i j)))))))))))))

def RecoveryLaw : Prop :=
allRows (fun u => allCodes (fun c => allN (fun n => allN (fun d =>
  implies (Separated u c n d) (implies (leN three d) (KeepOne u c (Nearest u c)))))))

def WarningLaw : Prop :=
allRows (fun u => allCodes (fun c => allN (fun n => allN (fun d => allN (fun i => allWords (fun z =>
  implies (Separated u c n d) (implies (has i u) (implies (eqN (width z) n)
  (implies (leN two (mismatch (c i) z)) (implies (ltN (successor (mismatch (c i) z)) d)
    (eqN (Nearest u c z) zero)))))))))))

def ShadowLaw : Prop :=
allRows (fun u => allCodes (fun c => allN (fun n => allN (fun k => allN (fun i =>
  implies (Separated u c n (successor k)) (implies (leN two k) (implies (has i u)
   (both (onceB (Shadows u c i k)) (eqN (cards (Shadows u c i k)) (Price u c i (successor k)))))))))))

def ForcedLaw : Prop :=
allRows (fun u => allCodes (fun c => allN (fun n => allN (fun k => allN (fun i => allWords (fun z =>
  implies (Separated u c n (successor k)) (implies (leN two k) (implies (has i u)
  (iffP (memberB z (Shadows u c i k)) (allJudges (fun f => implies (KeepOne u c f)
      (memberB z (WrongSet c i k f)))))))))))))

def MinimumLaw : Prop :=
allRows (fun u => allCodes (fun c => allN (fun n => allN (fun k => allN (fun i =>
  implies (Separated u c n (successor k)) (implies (leN two k) (implies (has i u)
    (MinimumAt u c i k (Price u c i (successor k))))))))))

def DeletionLaw : Prop :=
allWords (fun x => allWords (fun y => allN (fun a =>
  implies (eqN (width x) (width y)) (implies (ltN a (width x))
    (eqN (addN (mismatch (tailAt a x) (tailAt a y)) (Disagrees x y a)) (mismatch x y))))))

def SumLaw : Prop :=
allWords (fun x => allWords (fun y =>
  implies (eqN (width x) (width y)) (eqN (SumOver (indices (width x)) (Disagrees x y)) (mismatch x y))))

def PunctureLaw : Prop :=
allRows (fun u => allCodes (fun c => allN (fun n => allN (fun d => allN (fun a =>
  implies (Separated u c n d) (implies (ltN a n)
    (Separated u (DeleteOne c a) (minus n one) (minus d one))))))))

def SplitCostLaw : Prop :=
allRows (fun u => allCodes (fun c => allN (fun n => allN (fun d => allN (fun i =>
  implies (Separated u c n d) (implies (leN four d) (implies (has i u)
    (eqN (DeletionCost u c i n d) (timesN (minus d one) (Price u c i d))))))))))

def MarkedLaw : Prop :=
allN (fun m => allN (fun k =>
  eqN (timesN (successor m) (binom m k)) (timesN (successor k) (binom (successor m) (successor k)))))

def AverageLaw : Prop :=
allRows (fun u => allCodes (fun c => allN (fun n => allN (fun d => allN (fun i =>
  implies (Separated u c n d) (implies (leN four d) (implies (has i u) (implies (leN d n)
    (eqN (timesN (DeletionCost u c i n d) (binom n (minus d one)))
      (timesN (timesN n (binom (minus n one) (minus d two))) (Price u c i d)))))))))))

def LinkLaw : Prop :=
allRows (fun r => allN (fun i => allN (fun j =>
  eqN (mismatch (Plain r i) (Plain r j)) (Distance r i j))))

def RepairedLaw : Prop :=
allRows (fun r => allN (fun h => allN (fun i => allN (fun j =>
  implies (Missing r h) (implies (ltN i eight) (implies (ltN j eight)
  (both (eqN (mismatch (Plain (push h r) i) (Plain (push h r) j)) (CleanGap i j))
    (eqN (mismatch (Plain r i) (Plain r j)) (ShortGap h i j)))))))))

def WalkLaw : Prop :=
eqB (belowAll eight (fun h => belowAll eight (Walk h))) lit

def ProfileLaw : Prop :=
eqB (belowAll sixteen (fun h => belowAll eight (Stats h))) lit

def SafetyLaw : Prop :=
allRows (fun r => allN (fun h =>
  implies (SheetOK r) (implies (Missing r h)
   (both (Separated Universe (Plain r) seven three) (Separated Universe (Plain (push h r)) eight four)))))

def UniqueBitLaw : Prop :=
allRows (fun r => allN (fun h => allLamps (fun b =>
  implies (SheetOK r) (implies (Missing r h)
    (iffP (Separated Universe (Tagged r b) eight four) (MatchLamp h b))))))

def OppositesLaw : Prop :=
allRows (fun r => allN (fun h => allLamps (fun b => allN (fun i =>
  implies (SheetOK r) (implies (Missing r h)
   (implies (Separated Universe (Tagged r b) eight four) (implies (ltN i eight)
       (eqB (b (Opp i)) (notB (b i))))))))))

def InvoicePriceLaw : Prop :=
allRows (fun r => allN (fun h => allN (fun i =>
  implies (SheetOK r) (implies (Missing r h) (implies (ltN i eight)
  (both (eqN (Price Universe (Plain r) i three) nine)
        (eqN (Price Universe (Plain (push h r)) i four) twentyFour)))))))

def SevenLaw : Prop :=
allRows (fun r => allN (fun i =>
  implies (SheetOK r) (implies (ltN i eight)
    (Trade r i two nine twentyOne))))

def EightLaw : Prop :=
allRows (fun r => allN (fun h => allN (fun i =>
  implies (SheetOK r) (implies (Missing r h) (implies (ltN i eight)
    (Trade (push h r) i three twentyFour fiftySix))))))

def FractionLaw : Prop :=
both (eqN (timesN seven nine) (timesN three twentyOne))
     (eqN (timesN seven twentyFour) (timesN three fiftySix))

def LateLaw : Prop :=
allRows (fun r => allN (fun i => allRemaps (fun g => allJudges (fun f =>
  implies (SheetOK r) (implies (ltN i eight) (implies (KeepOne Universe (Plain r) (Late g f))
    (leN nine (Mistakes (Plain r) i two (Late g f)))))))))

def AllDoublesLaw : Prop :=
allRows (fun r => allN (fun h => allN (fun i => allWords (fun z =>
  implies (SheetOK r) (implies (Missing r h) (implies (ltN i eight)
   (implies (memberB z (surround (Plain (push h r) i) two))
    (eqN (Nearest Universe (Plain (push h r)) z) zero))))))))

def ExampleLaw : Prop :=
both (both (eqN (mismatch bookA found) two) (eqN (mismatch bookD found) one))
   (both (eqN (Nearest Universe (Plain sample) found) four)
     (both (eqN (Counter (addBit off found)) zero) (eqN (Counter (Recheck found)) four)))

def CollisionLaw : Prop :=
allRemaps (fun g => allJudges (fun f =>
  implies (KeepOne Universe (Plain sample) (Late g f))
   (both (memberB found (surround (Plain sample zero) two))
      (eqN (Late g f found) four))))

def EveryDropLaw : Prop :=
allRows (fun r => allN (fun h => allN (fun i => allN (fun a =>
  implies (SheetOK r) (implies (Missing r h) (implies (ltN i eight) (implies (ltN a eight)
   (MinimumAt Universe (DeleteOne (Plain (push h r)) a) i two nine))))))))

def ProtectionLaw : Prop :=
allRows (fun u => allCodes (fun c => allN (fun n =>
  implies (Separated u c n three) (iffP (Possible u c) (Separated u c n four)))))

def SignalLaw : Prop :=
allRows (fun r => allN (fun h => allLamps (fun b =>
  implies (SheetOK r) (implies (Missing r h)
    (iffP (Possible Universe (Tagged r b)) (MatchLamp h b))))))

def RefusalLaw : Prop :=
allRows (fun r => allRemaps (fun g => allJudges (fun f =>
  implies (SheetOK r) (implies (KeepOne Universe (Plain r) (Late g f))
  (deny (StopTwo Universe (Plain r) (Late g f)))))))

private theorem first_aux (x : Bits) : mismatch x x=0 := by
  induction x with
  | nil => rfl
  | cons b s ih => simp [mismatch,ih]

theorem symmetric_law : SymmetricLaw := by
  intro x y
  change mismatch x y=mismatch y x
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons b s ih =>
    cases y with
    | nil => rfl
    | cons d t => cases b <;> cases d <;> simp [mismatch,ih t]

theorem triangle_law : TriangleLaw := by
  intro x y z p q
  change x.length=y.length at p
  change y.length=z.length at q
  change mismatch x z ≤ mismatch x y + mismatch y z
  induction x generalizing y z with
  | nil => cases y <;> cases z <;> simp_all [mismatch]
  | cons a x ih =>
    cases y with
    | nil => simp at p
    | cons b y =>
      cases z with
      | nil => simp at q
      | cons c z =>
        simp at p q
        have e := ih y z p q
        cases a <;> cases b <;> cases c <;> simp [mismatch] <;> omega

private theorem zero_aux (x z : Bits) (p : z.length=x.length) (h : mismatch x z=0) :
    z=x := by
  induction x generalizing z with
  | nil => simp_all
  | cons a x ih =>
    cases z with
    | nil => simp at p
    | cons b z =>
      simp at p
      by_cases t : a=b
      · subst b; simp [mismatch] at h
        rw [ih _ p h]
      · simp [mismatch,t] at h

theorem layer_law : LayerLaw := by
  intro x k z
  change z∈surround x k ↔ z.length=x.length ∧ mismatch x z=k
  induction x generalizing k z with
  | nil =>
    cases k <;> cases z <;> simp [surround,mismatch]
  | cons a x ih =>
    cases k with
    | zero =>
      simp only [surround,List.mem_singleton]
      exact ⟨fun e => e ▸ ⟨rfl,first_aux _⟩,fun p => zero_aux _ _ p.1 p.2⟩
    | succ k =>
      cases z with
      | nil => simp [surround]
      | cons b z =>
        cases a <;> cases b <;> simp [surround,ih,mismatch,Nat.add_comm]

private theorem cons_unique (b : Bool) {t : Batch} (q : t.Nodup) :
    (t.map (List.cons b)).Nodup :=
  List.Pairwise.map _ (fun _ _ h eq => h (List.cons.inj eq).2) q

theorem layer_size_law : LayerSizeLaw := by
  intro x k
  change (surround x k).Nodup ∧ (surround x k).length=binom x.length k
  induction x generalizing k with
  | nil => cases k <;> simp [surround,binom]
  | cons b s ih =>
    cases k with
    | zero => simp [surround,binom]
    | succ k =>
      rw [surround,List.nodup_append,List.length_append,List.length_map,List.length_map,
        List.length_cons,binom, (ih _).2,(ih _).2]
      refine ⟨⟨cons_unique _ (ih _).1, cons_unique _ (ih _).1,?_⟩,rfl⟩
      intro a p c q
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp p
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp q
      cases b <;> simp

private theorem near_iff (x z : Bits) :
    AtMostOne x z=true ↔ x.length=z.length ∧ mismatch x z≤1 := by
  change (decide (x.length=z.length) && decide (mismatch x z<2))=true ↔ _
  rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  omega

theorem disjoint_law : DisjointLaw := by
  intro u c n d i j z p b hi hj zi zj
  obtain ⟨a,r⟩ := (near_iff _ _).mp zi
  obtain ⟨e,s⟩ := (near_iff _ _).mp zj
  have t : mismatch (c i) (c j) ≤ mismatch (c i) z + mismatch z (c j) :=
    triangle_law _ _ _ a e.symm
  have w : mismatch z (c j)=mismatch (c j) z := symmetric_law _ _
  by_cases f : i=j
  · exact f
  have g : 3≤d := b
  have v : d≤mismatch (c i) (c j) := p.2.2 _ _ hi hj f
  omega

private theorem seen {u : Row} {c : Codes} {z : Bits} {j : Nat}
    (h : Nearest u c z = j+1) : j∈u ∧ AtMostOne (c j) z=true := by
  unfold Nearest findId at h
  cases e : u.find? (fun j=>AtMostOne (c j) z) with
  | none => simp [e] at h
  | some i =>
    simp [e] at h
    subst i
    exact ⟨List.mem_of_find?_eq_some e,List.find?_some (p:=fun j=>AtMostOne (c j) z) e⟩

theorem recovery_law : RecoveryLaw := by
  intro u c n d p b i z hi h
  change Nearest u c z=i+1
  cases e : Nearest u c z with
  | zero =>
    have q : (u.find? (fun j=>AtMostOne (c j) z))≠none := by
      intro t
      exact (List.find?_eq_none.mp t) i hi h
    unfold Nearest findId at e
    cases g : u.find? (fun j=>AtMostOne (c j) z) <;> simp_all
  | succ j =>
    have y := seen e
    exact congrArg Nat.succ (disjoint_law _ _ _ _ _ _ _ p b y.1 hi y.2 h)

theorem warning_law : WarningLaw := by
  intro u c n d i z p hi hz a b
  change Nearest u c z = 0
  cases e : Nearest u c z with
  | zero => rfl
  | succ j =>
    obtain ⟨hj,q⟩ := seen e
    obtain ⟨eq,len⟩ := (near_iff _ _).mp q
    have vi : (c i).length=n := p.2.1 _ hi
    have vz : z.length=n := hz
    have t : mismatch (c i) (c j)≤mismatch (c i) z + mismatch z (c j) :=
      triangle_law _ _ _ (vi.trans vz.symm) eq.symm
    have f : mismatch z (c j)=mismatch (c j) z := symmetric_law _ _
    have x : 2≤mismatch (c i) z := a
    have y : mismatch (c i) z+1<d := b
    have ne : i≠j := by intro r;subst j;omega
    have v : d≤mismatch (c i) (c j) := p.2.2 _ _ hi hj ne
    omega

private theorem one_closer (x y : Bits) (s : x.length=y.length) :
    ((surround y 1).filter (fun z=>decide (mismatch x z+1=mismatch x y))).length =
      mismatch x y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [surround,mismatch]
  | cons b x ih =>
    cases y with
    | nil => simp at s
    | cons a y =>
      simp at s
      have h := ih y s
      rw [surround,List.filter_append,List.length_append,List.filter_map,List.length_map,
          surround]
      cases a <;> cases b <;>
        simp [Function.comp_def,mismatch,Nat.add_comm,Nat.add_left_comm] at h ⊢ <;>
        first | exact h | exact (Nat.add_comm _ _).trans (congrArg (fun z=>z+1) h)

private theorem from_one (x y : Bits) (s : x.length=y.length) (k : Nat) (g : 2≤k)
    (p : x=y ∨ k+1≤mismatch x y) :
    ((Reach y).filter (fun z=>sameN (mismatch x z) k)).length =
      if mismatch x y=k+1 then k+1 else 0 := by
  by_cases e : mismatch x y=k+1
  · have t := one_closer x y s
    rw [e] at t
    rw [ite_eq_left e,← t]
    congr 1
  · rw [ite_eq_right e,List.filter_eq_nil_iff.mpr]
    · rfl
    intro z hz q
    obtain ⟨len,m⟩ := (layer_law y 1 z).mp hz
    have f : z.length=y.length := len
    have a : mismatch y z=1 := m
    have b : mismatch x z=k := of_decide_eq_true (show decide (mismatch x z=k)=true from q)
    have r : mismatch x y ≤ mismatch x z + mismatch z y :=
      triangle_law _ _ _ (s.trans f.symm) f
    have w : mismatch z y=mismatch y z := symmetric_law _ _
    rcases p with h|h
    · subst y;omega
    · omega

private theorem inside {x z : Bits} (p : z∈Reach x) :
    z.length=x.length ∧ mismatch x z=1 := (layer_law _ _ _).mp p

private theorem touch {x z : Bits} (p : z∈Reach x) : AtMostOne x z=true :=
  (near_iff _ _).mpr ⟨(inside p).1.symm,Nat.le_of_eq (inside p).2⟩

private theorem independent {u : Row} {c : Codes} {n d : Nat} (p : Separated u c n d)
    (q : 3≤d) (v : Row) (nd : v.Nodup) (sub : v ⊆ u) :
    (v.flatMap (fun j=>Reach (c j))).Nodup := by
  induction v with
  | nil => exact List.nodup_nil
  | cons j v ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    have s : v ⊆ u := fun _ h => sub (List.mem_cons_of_mem _ h)
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨(layer_size_law _ _).1,ih b s,?_⟩
    intro z hz y hy h
    subst y
    obtain ⟨k,hk,h'⟩ := List.mem_flatMap.mp hy
    have eq : j=k := disjoint_law _ _ _ _ _ _ _ p q (sub (List.mem_cons_self ..)) (s hk)
      (touch hz) (touch h')
    exact a (eq.symm ▸ hk)

private theorem amount {u : Row} {c : Codes} {n k i : Nat}
    (p : Separated u c n (k+1)) (q : 2≤k) (hi : i∈u) (v : Row) (sub : v ⊆ u) :
    cards (Shadows v c i k)=Price v c i (k+1) := by
  induction v with
  | nil => change 0=(k+1)*0;simp
  | cons j v ih =>
    have hj := sub (List.mem_cons_self ..)
    have len : (c i).length=(c j).length :=
      Eq.trans (show (c i).length=n from p.2.1 _ hi) (show (c j).length=n from p.2.1 _ hj).symm
    have w : c i=c j ∨ k+1≤mismatch (c i) (c j) := by
      by_cases e : i=j
      · exact Or.inl (congrArg c e)
      · exact Or.inr (p.2.2 _ _ hi hj e)
    have f := from_one _ _ len k q w
    have t := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    unfold Shadows cards presentB collectB Price timesN Neighbors countIf at t ⊢
    rw [List.flatMap_cons,List.filter_append,List.length_append,t,f,List.filter_cons]
    by_cases e : mismatch (c i) (c j)=k+1
    · simp [e,sameN,Nat.mul_succ]; exact Nat.add_comm _ _
    · simp [e,sameN]

theorem shadow_law : ShadowLaw := by
  intro u c n k i p b hi
  have g : 2≤k := b
  exact ⟨(independent p (by change 3≤k+1;omega) u p.1 (fun _ h=>h)).sublist
    List.filter_sublist,amount p g hi u (fun _ h=>h)⟩

private theorem bad_iff (f : Judge) (i : Nat) (z : Bits) :
    Wrong f i z=true ↔ f z≠0 ∧ f z≠i+1 := by
  change ((!decide (f z=0)) && (!decide (f z=i+1)))=true ↔ _
  simp

private theorem shadow_spec {u : Row} {c : Codes} {i k : Nat} {z : Bits} :
    z∈Shadows u c i k ↔ (∃ j∈u,z∈Reach (c j)) ∧ mismatch (c i) z=k := by
  unfold Shadows presentB collectB sameN
  rw [List.mem_filter,List.mem_flatMap,decide_eq_true_eq]

private theorem bad_spec {f : Judge} {c : Codes} {i k : Nat} {z : Bits} :
    z∈WrongSet c i k f ↔ (z.length=(c i).length ∧ mismatch (c i) z=k) ∧
    (f z≠0 ∧ f z≠i+1) := by
  unfold WrongSet presentB
  rw [List.mem_filter,bad_iff]
  exact and_congr_left' (layer_law _ _ _)

private theorem subset_bad {u : Row} {c : Codes} {n k i : Nat} {f : Judge}
    (p : Separated u c n (k+1)) (q : 2≤k) (hi : i∈u) (r : KeepOne u c f) :
    Shadows u c i k ⊆ WrongSet c i k f := by
  intro z h
  obtain ⟨⟨j,hj,w⟩,d⟩ := shadow_spec.mp h
  have e : f z=j+1 := r j z hj (touch w)
  obtain ⟨a,b⟩ := inside w
  have t : (c j).length=n := p.2.1 _ hj
  have s : (c i).length=n := p.2.1 _ hi
  have ne : i≠j := by intro g; subst j;omega
  exact bad_spec.mpr ⟨⟨a.trans (t.trans s.symm),d⟩,by omega,by omega⟩

private theorem subset_shadow {u : Row} {c : Codes} {n k i : Nat}
    (p : Separated u c n (k+1)) (_q : 2≤k) (hi : i∈u) :
    WrongSet c i k (Nearest u c) ⊆ Shadows u c i k := by
  intro z h
  obtain ⟨⟨a,d⟩,b,f⟩ := bad_spec.mp h
  apply shadow_spec.mpr
  refine ⟨?_,d⟩
  cases e : Nearest u c z with
  | zero => exact (b e).elim
  | succ j =>
    obtain ⟨hj,w⟩ := seen e
    obtain ⟨eq,t⟩ := (near_iff _ _).mp w
    have ne : i≠j := by omega
    have g : k+1≤mismatch (c i) (c j) := p.2.2 _ _ hi hj ne
    have r : mismatch (c i) (c j) ≤ mismatch (c i) z + mismatch z (c j) :=
      triangle_law _ _ _ a.symm eq.symm
    have s : mismatch z (c j)=mismatch (c j) z := symmetric_law _ _
    exact ⟨j,hj,(layer_law _ _ _).mpr ⟨eq.symm,show mismatch (c j) z=1 by omega⟩⟩

theorem forced_law : ForcedLaw := by
  intro u c n k i z p q hi
  have h : 2≤k := q
  constructor
  · intro s f r
    exact subset_bad p h hi r s
  · intro s
    exact subset_shadow p h hi (s _ (recovery_law _ _ _ _ p (show 3≤k+1 by omega)))

theorem minimum_law : MinimumLaw := by
  intro u c n k i p q hi
  have h : 2≤k := q
  obtain ⟨nd,len⟩ := shadow_law _ _ _ _ _ p q hi
  have unique : (Shadows u c i k).Nodup := nd
  have t : (Shadows u c i k).length=Price u c i (k+1) := len
  have near := recovery_law _ _ _ _ p (show 3≤k+1 by omega)
  have lower : ∀ f, KeepOne u c f → Price u c i (k+1)≤Mistakes c i k f :=
    fun _ s => t ▸ unique.length_le_of_subset (subset_bad p h hi s)
  refine ⟨near, Nat.le_antisymm ?_ (lower _ near),lower⟩
  have nod : (surround (c i) k).Nodup := (layer_size_law _ _).1
  have nn : (WrongSet c i k (Nearest u c)).Nodup := nod.sublist List.filter_sublist
  exact Nat.le_trans (nn.length_le_of_subset (subset_shadow p h hi)) (Nat.le_of_eq t)

private theorem lost (a : Nat) (x : Bits) (b : a<x.length) :
    (tailAt a x).length=x.length-1 := by
  induction x generalizing a with
  | nil => simp at b
  | cons e t ih =>
    cases a with
    | zero => simp [tailAt]
    | succ k =>
      simp at b
      simp only [tailAt,List.length_cons,ih k b]
      omega

theorem deletion_law : DeletionLaw := by
  intro x y a e b
  change x.length=y.length at e
  change a<x.length at b
  change mismatch (tailAt a x) (tailAt a y)+Disagrees x y a=mismatch x y
  induction x generalizing y a with
  | nil => simp at b
  | cons h x ih =>
    cases y with
    | nil => simp at e
    | cons j y =>
      simp at e
      cases a with
      | zero =>
        cases h <;> cases j <;>
          simp [tailAt,Disagrees,Digit,choose,notB,sameBool,atB,mismatch,one,zero,Nat.add_comm]
      | succ a =>
        simp at b
        change _ + mismatch (tailAt a x) (tailAt a y) + Disagrees x y a = _ + mismatch x y
        rw [Nat.add_assoc,ih y a e b]

theorem sum_law : SumLaw := by
  intro x y e
  change x.length=y.length at e
  change mass ((List.range x.length).map (Disagrees x y))=mismatch x y
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons h x ih =>
    cases y with
    | nil => simp at e
    | cons j y =>
      simp at e
      rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,mass]
      have t : Disagrees (h::x) (j::y) ∘ Nat.succ = Disagrees x y := rfl
      rw [t, ih y e]
      cases h <;> cases j <;> rfl

theorem puncture_law : PunctureLaw := by
  intro u c n d a p b
  have g : a<n := b
  refine ⟨p.1,?_,?_⟩
  · intro i hi
    have e : (c i).length=n := p.2.1 _ hi
    exact (lost a (c i) (by omega)).trans (congrArg (fun m=>m-1) e)
  · intro i j hi hj ne
    have s : (c i).length=n := p.2.1 _ hi
    have t : (c j).length=n := p.2.1 _ hj
    have a1 : d≤mismatch (c i) (c j) := p.2.2 i j hi hj ne
    have h := deletion_law (c i) (c j) a (s.trans t.symm)
      (show a<(c i).length by omega)
    change mismatch (tailAt a (c i)) (tailAt a (c j)) + Disagrees (c i) (c j) a=
      mismatch (c i) (c j) at h
    change d-1≤mismatch (tailAt a (c i)) (tailAt a (c j))
    have l : Disagrees (c i) (c j) a ≤ 1 := by
      unfold Disagrees Digit choose one zero
      split <;> omega
    omega

private theorem sum_equal {v : Row} {f g : Nat → Nat}
    (h : ∀ a∈v,f a=g a) : SumOver v f=SumOver v g :=
  congrArg mass (List.map_congr_left h)

private theorem sum_add (v : Row) (f g : Nat → Nat) :
    SumOver v (fun a=>f a+g a)=SumOver v f+SumOver v g := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    change (f a+g a)+SumOver v _=(f a+SumOver v f)+(g a+SumOver v g)
    rw [ih];omega

private theorem sum_zero (v : Row) : SumOver v (fun _=>0)=0 := by
  induction v with
  | nil => rfl
  | cons _ _ ih => exact Nat.zero_add _ |>.trans ih

private theorem sum_scale (v : Row) (f : Nat → Nat) (d : Nat) :
    SumOver v (fun a=>d*f a)=d*SumOver v f := by
  induction v with
  | nil => exact (Nat.mul_zero _).symm
  | cons a v ih =>
    change d*f a+SumOver v _=d*(f a+SumOver v f)
    rw [ih,Nat.mul_add]

private theorem singleton_cost (n d : Nat) (hd : 4≤d) (x y : Bits)
    (s : x.length=n) (t : y.length=n) (h : x=y ∨ d≤mismatch x y) :
    SumOver (indices n) (fun a=>
      if mismatch (tailAt a x) (tailAt a y)=d-1 then 1 else 0) =
      if mismatch x y=d then d else 0 := by
  by_cases e : mismatch x y=d
  · rw [ite_eq_left e]
    have f : SumOver (indices n) (Disagrees x y) = d := by
      rw [← s]
      exact (show SumOver (indices x.length) (Disagrees x y)=mismatch x y from
        sum_law _ _ (s.trans t.symm)).trans e
    refine Eq.trans (sum_equal ?_) f
    intro a ha
    have b : a<n := List.mem_range.mp ha
    have l : mismatch (tailAt a x) (tailAt a y)+Disagrees x y a=mismatch x y :=
      deletion_law _ _ _ (s.trans t.symm) (show a<x.length by omega)
    unfold Disagrees Digit choose one zero at l ⊢
    split at l <;> split <;> omega
  · rw [ite_eq_right e]
    refine Eq.trans (sum_equal ?_) (sum_zero (indices n))
    intro a ha
    have b : a<n := List.mem_range.mp ha
    have l : mismatch (tailAt a x) (tailAt a y)+Disagrees x y a=mismatch x y :=
      deletion_law _ _ _ (s.trans t.symm) (show a<x.length by omega)
    have y1 : Disagrees x y a ≤ 1 := by unfold Disagrees Digit choose one zero;split <;> omega
    split
    · rcases h with g|g
      · subst y;rw [first_aux x] at l;omega
      · omega
    · rfl

private theorem charge {u : Row} {c : Codes} {i n d : Nat}
    (p : Separated u c n d) (hd : 4≤d) (hi : i∈u)
    (v : Row) (sub : v ⊆ u) :
    SumOver (indices n) (fun a=>Neighbors v (DeleteOne c a) i (d-1))=
      Price v c i d := by
  induction v with
  | nil => exact (sum_zero _).trans (Nat.mul_zero _).symm
  | cons j v ih =>
    have hj := sub (List.mem_cons_self ..)
    have h : c i=c j ∨ d≤mismatch (c i) (c j) := by
      by_cases e : i=j
      · exact Or.inl (congrArg c e)
      · exact Or.inr (p.2.2 _ _ hi hj e)
    have t := ih (fun _ e => sub (List.mem_cons_of_mem _ e))
    have w := singleton_cost n d hd (c i) (c j) (p.2.1 i hi) (p.2.1 j hj) h
    let f := fun a=>if mismatch (tailAt a (c i)) (tailAt a (c j))=d-1 then 1 else 0
    let g := fun a=>Neighbors v (DeleteOne c a) i (d-1)
    have prep : ∀ a∈indices n,Neighbors (j::v) (DeleteOne c a) i (d-1)=f a+g a := by
      intro a _
      unfold f g Neighbors DeleteOne countIf sameN
      rw [List.filter_cons]
      split <;> simp_all [Nat.add_comm]
    rw [sum_equal prep,sum_add]
    unfold f g
    rw [w,t]
    unfold Price Neighbors timesN countIf sameN
    rw [List.filter_cons]
    by_cases eq : mismatch (c i) (c j)=d
    · simp [eq,Nat.mul_succ]
      exact Nat.add_comm _ _
    · simp [eq]

theorem split_cost_law : SplitCostLaw := by
  intro u c n d i p h hi
  unfold DeletionCost Price timesN
  rw [sum_scale]
  exact congrArg (fun x=>(d-1)*x) (charge p h hi u (fun _ l=>l))

private theorem first_col (m : Nat) : binom m 0=1 ∧ binom m 1=m := by
  induction m with
  | zero => exact ⟨rfl,rfl⟩
  | succ m ih => exact ⟨rfl,by rw [binom,ih.1,ih.2]⟩

theorem marked_law : MarkedLaw := by
  intro m k
  change (m+1)*binom m k=(k+1)*binom (m+1) (k+1)
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp [binom]
  | succ m ih =>
    cases k with
    | zero => rw [(first_col _).1,(first_col _).2,Nat.mul_one,Nat.one_mul]
    | succ k =>
      have a := ih k
      have b := ih (k+1)
      have pascal (x y : Nat) : binom (x+1) (y+1)=binom x (y+1)+binom x y := by rw [binom]
      rw [pascal m k,pascal (m+1) (k+1)]
      rw [Nat.succ_mul,Nat.mul_add,a,b]
      rw [← pascal m k,Nat.mul_add]
      rw [Nat.succ_mul (k+1) (binom (m+1) (k+1))]
      omega

theorem average_law : AverageLaw := by
  intro u c n d i p h hi g
  have hd : 4≤d := h
  have hn : d≤n := g
  have t : DeletionCost u c i n d = (d-1)*Price u c i d :=
    split_cost_law _ _ _ _ _ p h hi
  have a := marked_law (n-1) (d-2)
  change (n-1+1)*binom (n-1) (d-2) = (d-2+1)*binom (n-1+1) (d-2+1) at a
  rw [show n-1+1=n by omega,show d-2+1=d-1 by omega] at a
  change DeletionCost u c i n d*binom n (d-1) =
    n*binom (n-1) (d-2)*Price u c i d
  rw [t,a,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm (Price u c i d)]

private theorem word_step (b e : Bool) (x y : Bits) :
    mismatch (b::x) (e::y)=Digit (notB (sameBool b e))+mismatch x y := by
  cases b <;> cases e <;> rfl

theorem link_law : LinkLaw := by
  intro r i j
  change mismatch (Plain r i) (Plain r j)=Distance r i j
  induction r with
  | nil => rfl
  | cons a r ih =>
    change mismatch (Answer a i::Plain r i) (Answer a j::Plain r j)=_
    rw [word_step,ih]
    unfold Distance countIf
    rw [List.filter_cons]
    cases notB (sameBool (Answer a i) (Answer a j)) <;> simp [Digit,choose,one,zero,Nat.add_comm]

theorem repaired_law : RepairedLaw := by
  intro r h i j p q g
  have e : mismatch (Plain (h::r) i) (Plain (h::r) j)=CleanGap i j :=
    Eq.trans (show mismatch _ _=Distance _ _ _ from link_law (h::r) i j) (round_law r h i j p q g)
  refine ⟨e,?_⟩
  change mismatch (Answer h i :: Plain r i) (Answer h j :: Plain r j)=_ at e
  rw [word_step] at e
  change mismatch (Plain r i) (Plain r j)=CleanGap i j-Digit (notB (sameBool (Answer h i) (Answer h j)))
  omega

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

theorem walk_law : WalkLaw := by
  rfl

theorem profile_law : ProfileLaw := by
  rfl

private theorem row_length (r : Row) (i : Nat) : (Plain r i).length=r.length :=
  List.length_map _

private theorem clean_four (i j : Nat) (ne : i≠j) : 4 ≤ CleanGap i j := by
  unfold CleanGap choose
  have b : sameN i j=false := decide_eq_false ne
  rw [b]
  split <;> first | split <;> decide | contradiction

theorem safety_law : SafetyLaw := by
  intro r h s p
  have w : r.length=7 := s.1
  have nd : Universe.Nodup := List.nodup_range
  refine ⟨⟨nd,fun i _=> (row_length r i).trans w,?_⟩,⟨nd,?_,?_⟩⟩
  · intro i j hi hj ne
    have t : i<8 := List.mem_range.mp hi
    have u : j<8 := List.mem_range.mp hj
    have d : mismatch (Plain r i) (Plain r j)=ShortGap h i j := (repaired_law r h i j p t u).2
    change 3≤mismatch (Plain r i) (Plain r j)
    rw [d]
    have b := clean_four i j ne
    unfold ShortGap minus Digit choose one zero
    split <;> omega
  · intro i _
    change (Plain (h::r) i).length=8
    rw [row_length,List.length_cons,w]
  · intro i j hi hj ne
    have d := (repaired_law r h i j p (List.mem_range.mp hi) (List.mem_range.mp hj)).1
    exact Nat.le_trans (clean_four i j ne) (Nat.le_of_eq (Eq.symm d))

private theorem all_aux {n : Nat} {p : Nat → Bool} (h : belowAll n p=true)
    (i : Nat) (u : i<n) : p i=true :=
  List.all_eq_true.mp h i (List.mem_range.mpr u)

private theorem any_aux {p : Nat → Bool} (h : anyBelow eight p=true) :
    ∃ i,i<8 ∧ p i=true := by
  obtain ⟨i,a,b⟩ := List.any_eq_true.mp h
  exact ⟨i,List.mem_range.mp a,b⟩

private theorem follow {h : Nat} (v : h<8) {b : Lamp}
    (step : ∀ i j,i<8 → j<8 → StepOK h i j=true →
      sameBool (b i) (Answer h i)=sameBool (b j) (Answer h j)) : MatchLamp h b := by
  intro i hi
  have w : Walk h i=true := all_aux (all_aux (n:=8) (p:=fun h=>belowAll eight (Walk h))
    walk_law h v) i hi
  obtain ⟨a,ha,wa⟩ := any_aux w
  obtain ⟨j,hj,g⟩ := any_aux wa
  unfold andB at g
  rw [Bool.and_eq_true,Bool.and_eq_true] at g
  exact ((step 0 a (by decide) ha g.1).trans ((step a j ha hj g.2.1).trans
    (step j i hj hi g.2.2))).symm

private theorem add_delta (r : Row) (b : Lamp) (i j : Nat) :
    mismatch (Tagged r b i) (Tagged r b j)=
      Digit (notB (sameBool (b i) (b j)))+mismatch (Plain r i) (Plain r j) :=
  word_step _ _ _ _

private theorem tied (x y p q : Bool)
    (h : Digit (notB (sameBool x y))=1)
    (g : Digit (notB (sameBool p q))=1) : sameBool p x=sameBool q y := by
  cases x <;> cases y <;> cases p <;> cases q <;> first | rfl | contradiction

private theorem uniform {r : Row} {h : Nat} {b : Lamp} (p : Missing r h)
    (s : Separated Universe (Tagged r b) 8 4) :
    MatchLamp h b := by
  apply follow p.1
  intro i j hi hj g
  unfold StepOK orB sameN at g
  rw [Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq] at g
  rcases g with e|e
  · subst j;rfl
  have ne : i≠j := by
    intro w;subst j
    have f : mismatch (Plain r i) (Plain r i)=3 := Eq.trans (repaired_law _ _ _ _ p hi hi).2 e
    rw [first_aux] at f;contradiction
  have v : 4≤mismatch (Tagged r b i) (Tagged r b j) :=
    s.2.2 _ _ (List.mem_range.mpr hi) (List.mem_range.mpr hj) ne
  have z : mismatch (Plain r i) (Plain r j)=3 := Eq.trans (repaired_law _ _ _ _ p hi hj).2 e
  rw [add_delta,z] at v
  have k := clean_four i j ne
  change CleanGap i j-Digit (notB (sameBool (Answer h i) (Answer h j)))=3 at e
  apply tied
  · cases q : notB (sameBool (Answer h i) (Answer h j))
    · rw [q] at e;change CleanGap i j-0=3 at e;omega
    · rfl
  · cases q : notB (sameBool (b i) (b j))
    · rw [q] at v;change 4≤0+3 at v;omega
    · rfl

private theorem two_delta (x y p q : Bool) (g : sameBool p x=sameBool q y) :
    sameBool p q=sameBool x y := by
  cases x <;> cases y <;> cases p <;> cases q <;> first | rfl | contradiction

theorem unique_bit_law : UniqueBitLaw := by
  intro r h b s p
  constructor
  · exact uniform p
  · intro ok
    have e := (safety_law r h s p).2
    refine ⟨e.1,fun i hi=>?_,?_⟩
    · change (Plain r i).length+1=8
      rw [row_length, show r.length=7 from s.1]
    · intro i j hi hj ne
      have a : sameBool (b i) (Answer h i) = sameBool (b j) (Answer h j) :=
        Eq.trans (ok i (List.mem_range.mp hi)) (Eq.symm (ok j (List.mem_range.mp hj)))
      have t : 4≤mismatch (Tagged r (Answer h) i) (Tagged r (Answer h) j) :=
        e.2.2 i j hi hj ne
      change 4≤mismatch (Tagged r b i) (Tagged r b j)
      rw [add_delta,two_delta _ _ _ _ a,← add_delta]
      exact t

theorem opposites_law : OppositesLaw := by
  intro r h b i _ p s hi
  have v : h<8 := p.1
  have t : i<8 := hi
  have a : Opp i<8 := by change 7-i<8;omega
  have ok := uniform p s
  have q : sameBool (b (Opp i)) (Answer h (Opp i)) = sameBool (b i) (Answer h i) :=
    Eq.trans (ok _ a) (Eq.symm (ok _ t))
  have y : Answer h (Opp i)=notB (Answer h i) := opposite_law _ _ (show h<16 by omega) t
  rw [y] at q
  change b (Opp i)=notB (b i)
  revert q
  cases b (Opp i) <;> cases b i <;> cases Answer h i <;> decide

private theorem profile_aux (a i : Nat) (va : a<16) (vi : i<8) :
    countIf Universe (fun j => sameN (ShortGap a i j) 3)=3 ∧
    countIf Universe (fun j => sameN (CleanGap i j) 4)=6 := by
  have h : Stats a i=true := all_aux (all_aux (n:=16) (p:=fun h=>belowAll eight (Stats h))
    profile_law a va) i vi
  unfold Stats andB sameN at h
  rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at h
  exact h

private theorem profile_count {c : Codes} {i a : Nat} (va : a<16) (vi : i<8)
    (g : ∀ j,j<8 → mismatch (c i) (c j)=ShortGap a i j) :
    Price Universe c i 3=9 := by
  have e : Neighbors Universe c i 3=3 := by
    refine Eq.trans ?_ (profile_aux _ _ va vi).1
    apply congrArg List.length
    apply List.filter_congr
    intro j hj
    rw [g _ (List.mem_range.mp hj)]
  change 3*Neighbors Universe c i 3=9
  rw [e]

theorem invoice_price_law : InvoicePriceLaw := by
  intro r h i _ p hi
  have t : h<8 := p.1
  have a : h<16 := by omega
  refine ⟨profile_count a hi (fun j hj=>(repaired_law _ _ _ _ p hi hj).2),?_⟩
  have e : Neighbors Universe (Plain (h::r)) i 4=6 := by
    refine Eq.trans ?_ (profile_aux _ _ a hi).2
    apply congrArg List.length
    apply List.filter_congr
    intro j hj
    have f : mismatch (Plain (h::r) i) (Plain (h::r) j)=CleanGap i j :=
      (repaired_law _ _ _ _ p hi (List.mem_range.mp hj)).1
    rw [f]
  change 4*Neighbors Universe (Plain (h::r)) i 4=24
  rw [e]

theorem seven_law : SevenLaw := by
  intro r i s hi
  obtain ⟨h,p⟩ := hole_law _ s
  have a : Price Universe (Plain r) i 3=9 := (invoice_price_law _ _ _ s p hi).1
  have b : (Plain r i).length=7 := (row_length _ _).trans s.1
  constructor
  · rw [← show 9=nine from rfl,← a]
    exact minimum_law _ _ _ 2 _ (safety_law _ _ s p).1 (by exact Nat.le_refl 2)
      (List.mem_range.mpr hi)
  · have f : cards (surround (Plain r i) 2)=binom (Plain r i).length 2 := (layer_size_law _ _).2
    rw [b] at f;exact f

theorem eight_law : EightLaw := by
  intro r h i s p hi
  have a : Price Universe (Plain (h::r)) i 4=24 := (invoice_price_law _ _ _ s p hi).2
  have b : (Plain (h::r) i).length=8 := by rw [row_length,List.length_cons,show r.length=7 from s.1]
  constructor
  · rw [← show 24=twentyFour from rfl,← a]
    exact minimum_law _ _ _ 3 _ (safety_law _ _ s p).2 (show 2≤3 by decide)
      (List.mem_range.mpr hi)
  · have f : cards (surround (Plain (h::r) i) 3)=binom (Plain (h::r) i).length 3 :=
      (layer_size_law _ _).2
    rw [b] at f;exact f

theorem fraction_law : FractionLaw := by
  exact ⟨rfl,rfl⟩

theorem late_law : LateLaw := by
  intro r i g f s hi a
  exact (seven_law _ _ s hi).1.2.2 _ a

theorem all_doubles_law : AllDoublesLaw := by
  intro r h i z s p hi b
  obtain ⟨len,dis⟩ := (layer_law _ _ _).mp b
  have a := (safety_law _ _ s p).2
  have hi' : i∈Universe := List.mem_range.mpr hi
  have g : mismatch (Plain (h::r) i) z=2 := dis
  exact warning_law _ _ _ _ _ _ a hi' (Eq.trans len (a.2.1 _ hi'))
    (show 2≤mismatch (Plain (h::r) i) z by omega)
    (show mismatch (Plain (h::r) i) z+1<4 by omega)

theorem example_law : ExampleLaw := by
  exact ⟨⟨rfl,rfl⟩,rfl,rfl,rfl⟩

theorem collision_law : CollisionLaw := by
  intro g f a
  exact ⟨(layer_law _ _ _).mpr ⟨rfl,rfl⟩,a 3 found
    (List.mem_range.mpr (show 3<8 by decide)) rfl⟩

private theorem chosen (r : Row) (a : Nat) (k : a<r.length) :
    label r a ∈ r ∧ ∀ i, atB (Plain r i) a=Answer (label r a) i := by
  induction r generalizing a with
  | nil => simp at k
  | cons b r ih =>
    cases a with
    | zero => exact ⟨List.mem_cons_self ..,fun _=>rfl⟩
    | succ a =>
      simp at k
      have p := ih _ k
      exact ⟨List.mem_cons_of_mem _ p.1,p.2⟩

theorem every_drop_law : EveryDropLaw := by
  intro r h i a s p hi ha
  have L : (h::r).length=8 := by rw [List.length_cons,show r.length=7 from s.1]
  have ha' : a<8 := ha
  obtain ⟨y,t⟩ := chosen (h::r) a (by omega)
  have v : label (h::r) a <16 := by
    rcases List.mem_cons.mp y with e|e
    · have f : h<8 := p.1
      rw [e];omega
    · exact s.2.1 _ e
  have e := (safety_law _ _ s p).2
  have g := puncture_law _ _ _ _ _ e ha
  have px : Price Universe (DeleteOne (Plain (h::r)) a) i 3=9 := by
    apply profile_count v hi
    intro j hj
    have l : (Plain (h::r) i).length=8 := (row_length _ _).trans L
    have m : (Plain (h::r) j).length=8 := (row_length _ _).trans L
    have z := deletion_law _ _ _ (l.trans m.symm)
      (show a<(Plain (h::r) i).length by omega)
    change mismatch (tailAt a (Plain (h::r) i)) (tailAt a (Plain (h::r) j))+
      Disagrees (Plain (h::r) i) (Plain (h::r) j) a=
      mismatch (Plain (h::r) i) (Plain (h::r) j) at z
    have f : mismatch (Plain (h::r) i) (Plain (h::r) j)=CleanGap i j :=
      (repaired_law _ _ _ _ p hi hj).1
    unfold Disagrees at z
    rw [t i,t j,f] at z
    unfold DeleteOne ShortGap minus
    omega
  rw [← show 9=nine from rfl,← px]
  exact minimum_law _ _ _ 2 _ g (Nat.le_refl 2) (List.mem_range.mpr hi)

theorem protection_law : ProtectionLaw := by
  intro u c n p
  constructor
  · rintro ⟨f,ok,halt⟩
    refine ⟨p.1,p.2.1,?_⟩
    intro i j hi hj ne
    have sep : 3≤mismatch (c i) (c j) := p.2.2 _ _ hi hj ne
    change 4≤mismatch (c i) (c j)
    by_cases g : mismatch (c i) (c j)=3
    · have s : (c i).length=n := p.2.1 _ hi
      have t : (c j).length=n := p.2.1 _ hj
      have z := from_one _ _ (s.trans t.symm) 2 (by decide) (Or.inr sep)
      rw [ite_eq_left g] at z
      obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos
        (show 0<((Reach (c j)).filter (fun w=>sameN (mismatch (c i) w) 2)).length by rw [z];decide))
      obtain ⟨hz,hh⟩ := List.mem_filter.mp hw
      have d : mismatch (c i) w=2 := of_decide_eq_true (show decide (mismatch (c i) w=2)=true from hh)
      have p1 : f w=j+1 := ok _ _ hj (touch hz)
      have p2 : f w=0 := halt _ _ hi ((layer_law _ _ _).mpr
        ⟨(inside hz).1.trans (t.trans s.symm),d⟩)
      omega
    · omega
  · intro s
    refine ⟨Nearest u c,recovery_law _ _ _ _ s (show 3≤4 by decide),?_⟩
    intro i z hi l
    obtain ⟨len,dis⟩ := (layer_law _ _ _).mp l
    have h : mismatch (c i) z=2 := dis
    exact warning_law _ _ _ _ _ _ s hi (Eq.trans len (s.2.1 _ hi))
      (show 2≤mismatch (c i) z by omega)
      (show mismatch (c i) z+1<4 by omega)

theorem signal_law : SignalLaw := by
  intro r h b s p
  have e := (safety_law _ _ s p).1
  have t : Separated Universe (Tagged r b) 8 3 := by
    refine ⟨e.1,?_,?_⟩
    · intro i hi
      change (Plain r i).length+1=8
      rw [show (Plain r i).length=7 from e.2.1 _ hi]
    · intro i j hi hj ne
      have z : 3≤mismatch (Plain r i) (Plain r j) := e.2.2 _ _ hi hj ne
      change 3≤mismatch (Tagged r b i) (Tagged r b j)
      rw [add_delta];omega
  exact Iff.trans (protection_law _ _ _ t) (unique_bit_law _ _ _ s p)

theorem refusal_law : RefusalLaw := by
  intro r g f s k halt
  have p : 9≤(WrongSet (Plain r) 0 2 (Late g f)).length :=
    late_law _ _ _ _ s (show 0<8 by decide) k
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos
    (Nat.lt_of_lt_of_le (show 0<9 by decide) p))
  obtain ⟨a,h⟩ := List.mem_filter.mp hz
  exact (bad_iff _ _ _).mp h |>.1 (halt 0 z (List.mem_range.mpr (show 0<8 by decide)) a)

end BeforeTheTrip
