import BeforeTheTrip

/-! A trusted call to resolve a held eight-position order. -/
namespace TheCallback
open RunNames LineItems BlindTables SecondPeak OneMoreBit CallSheet TwoAtTheTill FiveFaces BeforeTheTrip

def strings : Nat → Batch
  | 0 => [[]]
  | n+1 => (strings n).map (List.cons false) ++ (strings n).map (List.cons true)
def profiles (f : Bits → Row) (v : Batch) : History := v.map f
def freq (v : History) (t : Row) := (v.filter (fun a => a == t)).length
def nrows (v : History) (p : Row → Bool) := (v.filter p).length
def everyRow (v : History) (p : Row → Bool) := v.all p
def eachWord (v : Batch) (p : Bits → Bool) := v.all p
def listed (v : History) (p : Row → Bool) := v.any p
def containsN (r : Row) (i : Nat) := r.contains i
def someRows (p : Row → Prop) := ∃ r,p r
def someWord (p : Bits → Prop) := ∃ x,p x
def lastCall : Bits := [false,false,true,true,false,true,true,false]
def lines : Row := [1,2,3,4,5,6,7]
def noneR : Row := []
def oneLine (a : Nat) : Row := [a]
def askTwo (a b : Nat) : Row := [a,b]
def askThree (a b c : Nat) : Row := [a,b,c]
def costSet : Row := [0,2,3]
def flipReply (p : Bool) (q : Bool) := !(p==q)
def uniteAll (s : Row) (f : Nat → History) : History := s.flatMap f
def keepPlans (v : History) (f : Row → Bool) := v.filter f
def readPanel (f : Nat → Bool) : Row → Nat
  | [] => 0
  | j::r => Digit (f j) + 2*readPanel f r
def thirtyTwo : Nat := 32
def fortyEight : Nat := 48
def oneTwelve : Nat := 112
def twoTwentyFour : Nat := 224
def sizeOfMap (v : History) := v.length
def tableMap : History := [[1,2,4],[1,2,7],[1,4,7],[2,4,7],[3,5,6]]
private def records : History := [
  [],[],[],[2,4],[],[1],[0],[],[],[1,4],[0,4],[],[0,1,5],[],[],[0,1,4],
  [],[2],[0,2,6],[],[0,3],[],[],[0,2],[0],[],[],[0,2,4],[],[0,1],[],[],
  [],[1,2,7],[2],[],[1,3],[],[],[1,2],[1],[],[],[1,2,4],[],[],[0,1],[],
  [2,3],[],[],[],[],[1,2,3],[0,2,3],[],[],[1,2],[0,2],[],[0,1,3],[],[],[0,1,2],
  [],[4,7],[4,6],[],[5],[],[],[4],[4,5],[],[],[],[],[1,4,5],[0,4,5],[],
  [6],[],[],[2,4,6],[],[],[0,6],[],[],[4],[0,4,6],[],[0,5],[],[],[0,4],
  [7],[],[],[2,4,7],[],[1,7],[],[],[],[1,4,7],[4],[],[1,5],[],[],[1,4],
  [],[2,7],[2,6],[],[3],[],[],[2],[],[],[],[2,4],[],[1],[0],[],
  [],[7],[6],[],[3,5],[],[],[],[5],[],[],[4],[],[1,5],[0,5],[],
  [3,6],[],[],[2,6],[],[3],[0,3,6],[],[],[],[0,6],[],[0,3,5],[],[],[0],
  [3,7],[],[],[2,7],[],[1,3,7],[3],[],[],[1,7],[],[],[1,3,5],[],[],[1],
  [],[2,3,7],[2,3,6],[],[],[],[],[2,3],[3],[],[],[2],[],[1,3],[0,3],[],
  [5,6,7],[],[],[4,6,7],[],[5,7],[5,6],[],[],[4,5,7],[4,5,6],[],[],[],[],[4,5],
  [],[6,7],[],[],[3,5,6],[],[],[6],[5,6],[],[],[4,6],[],[5],[0,5,6],[],
  [],[],[6,7],[],[3,5,7],[],[],[7],[5,7],[],[],[4,7],[],[1,5,7],[5],[],
  [3,6,7],[],[],[2,6,7],[],[3,7],[3,6],[],[],[7],[6],[],[3,5],[],[],[]]

def Origins : Bits → Row :=
fun z => selectN Universe (fun i => sameN (mismatch (Protected i) z) two)

def OnHold : Bits → Nat → Prop :=
fun z i => both (ltN i eight) (both (eqN (width z) eight)
  (both (leN (mismatch (Protected i) z) two) (eqN (Counter z) zero)))

def Panels : History :=
profiles Origins (strings eight)

def SignatureOf : Bits → Row :=
fun m => selectN Universe (atB m)

def ModelCount : Row → Nat :=
fun s => choose (sameN (total s) zero) (addN oneTwelve thirtyTwo)
  (choose (andB (lessB (total s) four) (together (fun i j => notB (sameN i (Opp j))) s))
    (power (minus three (total s))) zero)

def FaceCheck : Bits → Bool :=
fun m => sameN (freq Panels (SignatureOf m)) (ModelCount (SignatureOf m))

def Span : Nat → Nat :=
fun n => nrows Panels (fun r => sameN (total r) n)

def SameHold : Nat → Nat → Prop :=
fun i j => someWord (fun z => both (OnHold z i) (OnHold z j))

def Encounter : Nat → Nat → Bool :=
fun i j => listed Panels (fun s => andB (containsN s i) (containsN s j))

def Safe : View → Prop :=
fun f => allWords (fun z => allN (fun i => allN (fun j =>
  implies (OnHold z i) (implies (OnHold z j) (implies (eqN (f i) (f j)) (eqN i j))))))

def Colors : View → Prop :=
fun f => allN (fun i => allN (fun j =>
  implies (Ordinary i j) (neN (f i) (f j))))

def TestEdge : Nat → Nat → Bool :=
fun i j => sameBool (Encounter i j) (notB (sameN i (Opp j)))

def Bounded : Nat → View → Prop :=
fun n f => allN (fun i => implies (ltN i eight) (ltN (f i) n))

def FourNames : View → Prop :=
fun f => allN (fun i => allN (fun j =>
  implies (ltN i four) (implies (ltN j four) (implies (eqN (f i) (f j)) (eqN i j)))))

def Twinned : View → Prop :=
fun f => allN (fun i => implies (ltN i eight) (eqN (f i) (f (Opp i))))

def Rate : Nat → Nat → Bool :=
fun i a => atB (Plain sample i) (minus seven a)

def Questions : Row → View :=
fun s i => readPanel (Rate i) s

def KeyReply : View :=
fun i => addN (timesN two (Digit (flipReply (Rate i one) (Rate i two))))
  (Digit (flipReply (Rate i two) (Rate i four)))

def KeyOK : Bool :=
belowAll eight (fun i => andB (lessB (KeyReply i) four)
    (belowAll eight (fun j => orB (sameN i j)
      (orB (sameN i (Opp j)) (notB (sameN (KeyReply i) (KeyReply j)))))))

def Fold : Nat → Nat :=
fun i => least i (Opp i)

def SeparateAll : View → Prop :=
fun f => allN (fun i => allN (fun j => implies (ltN i eight)
  (implies (ltN j eight) (implies (eqN (f i) (f j)) (eqN i j)))))

def Counterexample : Bool :=
andB (sameN (Questions (askTwo six three) zero) two)
    (andB (sameN (Questions (askTwo six three) two) one)
          (sameN (Questions (askTwo six three) three) three))

def UniqueOn : Row → View → Prop :=
fun r f => allN (fun i => allN (fun j => implies (has i r)
  (implies (has j r) (implies (eqN (f i) (f j)) (eqN i j)))))

def Separates : Row → Row → Bool :=
fun r s => each r (fun i => each r (fun j => orB (sameN i j)
  (notB (sameN (Questions s i) (Questions s j)))))

def Legal : Row → Prop :=
fun s => allN (fun a => implies (has a s) (both (leN one a) (leN a seven)))

def AllPairsToAsk : History :=
uniteAll lines (fun a => mapHist (askTwo a) (selectN lines (lessB a)))

def AllTriplesToAsk : History :=
uniteAll lines (fun a => uniteAll (selectN lines (lessB a)) (fun d =>
  mapHist (askThree a d) (selectN lines (lessB d))))

def BestTriples : History :=
keepPlans AllTriplesToAsk (Separates Universe)

def SingleWorks : Row → Bool :=
fun r => listed (mapHist oneLine lines) (Separates r)

def DoubleWorks : Row → Bool :=
fun r => listed AllPairsToAsk (Separates r)

def LocalCost : Row → Bool :=
fun r => andB (lessB (total r) four)
  (andB (sameBool (Separates r noneR) (lessB (total r) two))
    (andB (sameBool (SingleWorks r) (lessB (total r) three)) (DoubleWorks r)))

def RateCheck : Bool :=
belowAll eight (fun i => each lines (fun a =>
  flipReply (Rate i a) (Rate (Opp i) a)))

def PairBlock : Bool :=
each lines (fun a => andB (notB (Separates Universe (oneLine a)))
    (each lines (fun d => notB (Separates Universe (askTwo a d)))))

def CanAsk : Row → Row → Prop :=
fun r s => UniqueOn r (Questions s)

def ChooseAfter : Bits → Bool :=
fun z => LocalCost (Origins z)

def BestFixed : Row → Prop :=
fun s => Safe (Questions s)

def SizeTally : Nat :=
addN (Span one) (addN (Span two) (Span three))

def Events : Nat :=
addN (Span one) (addN (timesN two (Span two)) (timesN three (Span three)))

def WordsLaw : Prop :=
allN (fun n => allWords (fun z =>
  iffP (memberB z (strings n)) (eqN (width z) n)))

def DistinctLaw : Prop :=
allN (fun n =>
  both (onceB (strings n)) (eqN (cards (strings n)) (power n)))

def MeaningLaw : Prop :=
allWords (fun z => allN (fun i =>
  iffP (OnHold z i) (both (eqN (width z) eight) (has i (Origins z)))))

def IncidenceLaw : Prop :=
eqB (eachWord (strings eight) FaceCheck) lit

def MultiplicityLaw : Prop :=
allWords (fun x =>
  implies (eqN (width x) eight) (eqN (freq Panels (SignatureOf x)) (ModelCount (SignatureOf x))))

def CensusLaw : Prop :=
both (eqN (Span one) thirtyTwo) (both (eqN (Span two) fortyEight) (eqN (Span three) thirtyTwo))

def EdgesLaw : Prop :=
eqB (belowAll eight (fun i => belowAll eight (TestEdge i))) lit

def EncounterLaw : Prop :=
allN (fun i => allN (fun j =>
  iffP (SameHold i j) (both (ltN i eight) (both (ltN j eight) (neN i (Opp j))))))

def ColorsLaw : Prop :=
allMap (fun f =>
  iffP (Safe f) (Colors f))

def FourNamesLaw : Prop :=
allMap (fun f =>
  implies (Safe f) (FourNames f))

def SaturatedLaw : Prop :=
allMap (fun f => allN (fun a =>
  implies (FourNames f) (implies (Bounded four f) (implies (ltN a four)
    (someN (fun i => both (ltN i four) (eqN (f i) a)))))))

def FourLabelsLaw : Prop :=
allMap (fun f =>
  implies (Bounded four f) (iffP (Safe f) (both (FourNames f) (Twinned f))))

def KeyReplyLaw : Prop :=
both (Bounded four KeyReply) (Safe KeyReply)

def CapacityLaw : Prop :=
allN (fun n =>
  iffP (someMap (fun f => both (Bounded n f) (Safe f))) (leN four n))

def ChallengeLaw : Prop :=
both (sameBag (Origins lastCall) costSet) (eqB Counterexample lit)

def DecisionLaw : Prop :=
allRows (fun r => allRows (fun s =>
  iffP (eqB (Separates r s) lit) (CanAsk r s)))

def AfterLaw : Prop :=
eqB (everyRow Panels LocalCost) lit

def LateChoiceLaw : Prop :=
allWords (fun z =>
  implies (eqN (width z) eight) (eqB (ChooseAfter z) lit))

def NewOrderLaw : Prop :=
allWords (fun z =>
  implies (eqN (width z) eight) (someRows (fun s => both (Legal s)
    (both (leN (total s) two) (CanAsk (Origins z) s)))))

def TestLinesLaw : Prop :=
both (eqB RateCheck lit) (eqB PairBlock lit)

def FixedLaw : Prop :=
allRows (fun s =>
  implies (Legal s) (iffP (BestFixed s) (eqB (Separates Universe s) lit)))

def ThreeNeededLaw : Prop :=
allRows (fun s =>
  implies (Legal s) (implies (BestFixed s) (leN three (total s))))

def BestLaw : Prop :=
listEq BestTriples tableMap

def DeliveryLaw : Prop :=
both (eqN SizeTally oneTwelve) (eqN Events twoTwentyFour)

set_option maxHeartbeats 8000000
set_option maxRecDepth 18000

private theorem first_aux (b : Bool) {s : Batch} (p : s.Nodup) :
    (s.map (List.cons b)).Nodup :=
  List.Pairwise.map _ (fun _ _ h e=>h (List.cons.inj e).2) p

theorem words_law : WordsLaw := by
  intro n z
  change z∈strings n ↔ z.length=n
  induction n generalizing z with
  | zero => cases z <;> simp [strings]
  | succ n ih =>
    cases z with
    | nil => simp [strings]
    | cons b z => cases b <;> simp [strings,ih]

theorem distinct_law : DistinctLaw := by
  intro n
  change (strings n).Nodup ∧ (strings n).length=2^n
  induction n with
  | zero => simp [strings]
  | succ n ih =>
    rw [strings,List.nodup_append,List.length_append,List.length_map,List.length_map,
      ih.2,Nat.pow_succ]
    refine ⟨⟨first_aux _ ih.1,first_aux _ ih.1,?_⟩,by omega⟩
    intro a p c q
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp p
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp q
    simp

theorem meaning_law : MeaningLaw := by
  intro z i
  have len : (Protected i).length=8 := List.length_map _
  have match_iff : i∈Origins z ↔ i<8 ∧ mismatch (Protected i) z=2 := by
    unfold Origins selectN Universe indices sameN
    rw [List.mem_filter,List.mem_range,decide_eq_true_eq]
    rfl
  constructor
  · rintro ⟨hi,hz,b,g⟩
    have r : mismatch (Protected i) z≤2 := b
    have eq : z.length=8 := hz
    refine ⟨hz,match_iff.mpr ⟨hi,?_⟩⟩
    by_cases h : mismatch (Protected i) z=2
    · exact h
    have p := (safety_law _ _ concrete_law.1 concrete_law.2.1).2
    have fix := recovery_law _ _ _ _ p (show 3≤4 by decide)
    have q : AtMostOne (Protected i) z=true := by
      change (decide ((Protected i).length=z.length) &&
        decide (mismatch (Protected i) z<2))=true
      rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
      omega
    have f : Counter z=i+1 := fix _ _ (List.mem_range.mpr hi) q
    change Counter z=0 at g
    omega
  · rintro ⟨hz,mem⟩
    obtain ⟨hi,w⟩ := match_iff.mp mem
    have b : z∈surround (Protected i) 2 :=
      (layer_law _ _ _).mpr ⟨(show z.length=8 from hz).trans len.symm,w⟩
    exact ⟨hi,hz,Nat.le_of_eq w,all_doubles_law _ _ _ _ concrete_law.1 concrete_law.2.1 hi b⟩

private theorem recorded : Panels=records := by
  rfl

theorem census_law : CensusLaw := by
  unfold CensusLaw Span
  rw [recorded]
  exact ⟨rfl,rfl,rfl⟩

theorem edges_law : EdgesLaw := by
  unfold EdgesLaw TestEdge Encounter
  rw [recorded]
  rfl

private theorem fork (n : Nat) (f : Bits → Bool)
    (a : eachWord (strings n) (fun s=>f (false::s))=true)
    (b : eachWord (strings n) (fun s=>f (true::s))=true) :
    eachWord (strings (n+1)) f=true := by
  unfold eachWord
  rw [strings,List.all_append,List.all_map,List.all_map,Bool.and_eq_true]
  exact ⟨a,b⟩

private theorem slice_0 : eachWord (strings 4) (fun z=>
    sameN (freq records (SignatureOf (false::false::false::false::z)))
      (ModelCount (SignatureOf (false::false::false::false::z))))=true := by
  rfl

private theorem slice_1 : eachWord (strings 4) (fun z=>
    sameN (freq records (SignatureOf (false::false::false::true::z)))
      (ModelCount (SignatureOf (false::false::false::true::z))))=true := by
  rfl

private theorem slice_2 : eachWord (strings 4) (fun z=>
    sameN (freq records (SignatureOf (false::false::true::false::z)))
      (ModelCount (SignatureOf (false::false::true::false::z))))=true := by
  rfl

private theorem slice_3 : eachWord (strings 4) (fun z=>
    sameN (freq records (SignatureOf (false::false::true::true::z)))
      (ModelCount (SignatureOf (false::false::true::true::z))))=true := by
  rfl

private theorem slice_4 : eachWord (strings 4) (fun z=>
    sameN (freq records (SignatureOf (false::true::false::false::z)))
      (ModelCount (SignatureOf (false::true::false::false::z))))=true := by
  rfl

private theorem slice_5 : eachWord (strings 4) (fun z=>
    sameN (freq records (SignatureOf (false::true::false::true::z)))
      (ModelCount (SignatureOf (false::true::false::true::z))))=true := by
  rfl

private theorem slice_6 : eachWord (strings 4) (fun z=>
    sameN (freq records (SignatureOf (false::true::true::false::z)))
      (ModelCount (SignatureOf (false::true::true::false::z))))=true := by
  rfl

private theorem slice_7 : eachWord (strings 4) (fun z=>
    sameN (freq records (SignatureOf (false::true::true::true::z)))
      (ModelCount (SignatureOf (false::true::true::true::z))))=true := by
  rfl

private theorem slice_8 : eachWord (strings 4) (fun z=>
    sameN (freq records (SignatureOf (true::false::false::false::z)))
      (ModelCount (SignatureOf (true::false::false::false::z))))=true := by
  rfl

private theorem slice_9 : eachWord (strings 4) (fun z=>
    sameN (freq records (SignatureOf (true::false::false::true::z)))
      (ModelCount (SignatureOf (true::false::false::true::z))))=true := by
  rfl

private theorem slice_10 : eachWord (strings 4) (fun z=>
    sameN (freq records (SignatureOf (true::false::true::false::z)))
      (ModelCount (SignatureOf (true::false::true::false::z))))=true := by
  rfl

private theorem slice_11 : eachWord (strings 4) (fun z=>
    sameN (freq records (SignatureOf (true::false::true::true::z)))
      (ModelCount (SignatureOf (true::false::true::true::z))))=true := by
  rfl

private theorem slice_12 : eachWord (strings 4) (fun z=>
    sameN (freq records (SignatureOf (true::true::false::false::z)))
      (ModelCount (SignatureOf (true::true::false::false::z))))=true := by
  rfl

private theorem slice_13 : eachWord (strings 4) (fun z=>
    sameN (freq records (SignatureOf (true::true::false::true::z)))
      (ModelCount (SignatureOf (true::true::false::true::z))))=true := by
  rfl

private theorem slice_14 : eachWord (strings 4) (fun z=>
    sameN (freq records (SignatureOf (true::true::true::false::z)))
      (ModelCount (SignatureOf (true::true::true::false::z))))=true := by
  rfl

private theorem slice_15 : eachWord (strings 4) (fun z=>
    sameN (freq records (SignatureOf (true::true::true::true::z)))
      (ModelCount (SignatureOf (true::true::true::true::z))))=true := by
  rfl

theorem incidence_law : IncidenceLaw := by
  unfold IncidenceLaw FaceCheck eqB eight lit
  rw [recorded]
  apply fork 7
  all_goals apply fork 6
  all_goals apply fork 5
  all_goals apply fork 4
  · exact slice_0
  · exact slice_1
  · exact slice_2
  · exact slice_3
  · exact slice_4
  · exact slice_5
  · exact slice_6
  · exact slice_7
  · exact slice_8
  · exact slice_9
  · exact slice_10
  · exact slice_11
  · exact slice_12
  · exact slice_13
  · exact slice_14
  · exact slice_15

theorem multiplicity_law : MultiplicityLaw := by
  intro x w
  have t : eachWord (strings 8) FaceCheck=true := incidence_law
  have q : x∈strings 8 := (words_law _ _).mpr w
  have f := List.all_eq_true.mp t x q
  unfold eqN
  exact of_decide_eq_true (show decide (freq Panels (SignatureOf x)=ModelCount (SignatureOf x))=true from f)

private theorem exposed (i j : Nat) (p : i<8) (q : j<8) :
    Encounter i j=true ↔ i≠Opp j := by
  have a : belowAll eight (fun i=>belowAll eight (TestEdge i))=true := edges_law
  have b := List.all_eq_true.mp a i (List.mem_range.mpr p)
  have c : TestEdge i j=true := List.all_eq_true.mp b j (List.mem_range.mpr q)
  have t : Encounter i j=notB (sameN i (Opp j)) := of_decide_eq_true c
  rw [t]
  change (!decide (i=Opp j))=true ↔ _
  simp

theorem encounter_law : EncounterLaw := by
  intro i j
  constructor
  · rintro ⟨z,a,b⟩
    obtain ⟨e,m⟩ := (meaning_law z i).mp a
    have t : j∈Origins z := ((meaning_law z j).mp b).2
    refine ⟨a.1,b.1,(exposed i j a.1 b.1).mp ?_⟩
    apply List.any_eq_true.mpr
    refine ⟨Origins z,List.mem_map.mpr ⟨z,(words_law _ _).mpr e,rfl⟩,?_⟩
    exact (Bool.and_eq_true _ _).mpr ⟨List.contains_iff_mem.mpr m,List.contains_iff_mem.mpr t⟩
  · rintro ⟨p,q,ne⟩
    have t : Encounter i j=true := (exposed i j p q).mpr ne
    obtain ⟨v,h,e⟩ := List.any_eq_true.mp t
    obtain ⟨z,x,rfl⟩ := List.mem_map.mp h
    have g := (Bool.and_eq_true _ _).mp e
    have w := (words_law _ _).mp x
    exact ⟨z,(meaning_law _ _).mpr ⟨w,List.contains_iff_mem.mp g.1⟩,
      (meaning_law _ _).mpr ⟨w,List.contains_iff_mem.mp g.2⟩⟩

theorem colors_law : ColorsLaw := by
  intro f
  constructor
  · intro p i j h e
    obtain ⟨z,a,b⟩ := (encounter_law i j).mpr ⟨h.1,h.2.1,h.2.2.2⟩
    exact h.2.2.1 (p z i j a b e)
  · intro q z i j a b e
    have h := (encounter_law i j).mp ⟨z,a,b⟩
    by_cases u : i=j
    · exact u
    exact (q i j ⟨h.1,h.2.1,u,h.2.2⟩ e).elim

theorem four_names_law : FourNamesLaw := by
  intro f s i j a b e
  have p : i<4 := a
  have q : j<4 := b
  by_cases h : i=j
  · exact h
  · have g : Ordinary i j := by
      change i<8 ∧ j<8 ∧ i≠j ∧ i≠7-j
      omega
    exact ((colors_law _).mp s _ _ g e).elim

private theorem full_small (a b c d t : Nat) (p : a<4) (q : b<4) (s : c<4) (r : d<4)
    (w : t<4) (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) (cd : c≠d) :
    a=t ∨ b=t ∨ c=t ∨ d=t := by
  omega

theorem saturated_law : SaturatedLaw := by
  intro f a g b p
  have h (i j : Nat) (s : i<4) (t : j<4) (q : i≠j) : f i≠f j :=
    fun e => q (g _ _ s t e)
  have u (i : Nat) (q : i<8) : f i<4 := b i q
  have t := full_small (f 0) (f 1) (f 2) (f 3) a (u _ (by decide)) (u _ (by decide))
    (u _ (by decide)) (u _ (by decide)) p
  have w : f 0=a ∨ f 1=a ∨ f 2=a ∨ f 3=a := by
    apply t
    all_goals apply h <;> decide
  rcases w with e|e|e|e
  · exact ⟨0,show 0<4 by decide,e⟩
  · exact ⟨1,show 1<4 by decide,e⟩
  · exact ⟨2,show 2<4 by decide,e⟩
  · exact ⟨3,show 3<4 by decide,e⟩

private theorem folded {f : View} (p : Safe f) (b : Bounded four f) (i : Nat) (e : i<8) :
    f i=f (Fold i) := by
  obtain ⟨j,h,g⟩ := saturated_law _ _ (four_names_law _ p) b (b i e)
  have a : j<4 := h
  have d : j=i ∨ j=7-i := by
    by_cases s : j=i
    · exact Or.inl s
    by_cases t : j=7-i
    · exact Or.inr t
    exact ((colors_law f).mp p j i ⟨show j<8 by omega,e,s,t⟩ g).elim
  have t : j=Fold i := by change j=min i (7-i);omega
  exact (Eq.symm g).trans (congrArg f t)

theorem four_labels_law : FourLabelsLaw := by
  intro f b
  constructor
  · intro p
    refine ⟨four_names_law _ p,?_⟩
    intro i e
    have k : i<8 := e
    have t : Fold i=Fold (Opp i) := by change min i (7-i)=min (7-i) (7-(7-i));omega
    exact (folded p b i k).trans ((congrArg f t).trans
      (folded p b _ (show Opp i<8 by change 7-i<8;omega)).symm)
  · rintro ⟨v,t⟩
    apply (colors_law f).mpr
    intro i j h eq
    have small (a : Nat) (k : a<8) : Fold a<4 ∧ f a=f (Fold a) := by
      change min a (7-a)<4 ∧ f a=f (min a (7-a))
      by_cases g : a≤7-a
      · rw [Nat.min_eq_left g];omega
      · rw [Nat.min_eq_right (by omega)]
        exact ⟨by omega,t _ k⟩
    change i<8 ∧ j<8 ∧ i≠j ∧ i≠7-j at h
    obtain ⟨x,e⟩ := small i h.1
    obtain ⟨y,z⟩ := small j h.2.1
    have a : Fold i=Fold j := v _ _ x y (e.symm.trans (Eq.trans eq z))
    change min i (7-i)=min j (7-j) at a
    omega

theorem key_reply_law : KeyReplyLaw := by
  have h : KeyOK=true := rfl
  have t (i : Nat) (k : i<8) := (Bool.and_eq_true _ _).mp
    (List.all_eq_true.mp h i (List.mem_range.mpr k))
  constructor
  · intro i a
    exact (show KeyReply i<4 from of_decide_eq_true (t i a).1)
  · apply (colors_law _).mpr
    intro i j p
    have q := List.all_eq_true.mp (t i p.1).2 j (List.mem_range.mpr p.2.1)
    unfold orB sameN notB at q
    have i1 : i≠j := p.2.2.1
    have i2 : i≠Opp j := p.2.2.2
    simp only [decide_eq_false i1,decide_eq_false i2,Bool.false_or,Bool.not_eq_true',
      decide_eq_false_iff_not] at q
    exact q

theorem capacity_law : CapacityLaw := by
  intro n
  constructor
  · rintro ⟨f,b,p⟩
    by_cases h : 4≤n
    · exact h
    have r : Bounded four f := by
      intro i e
      have a : f i<n := b _ e
      change f i<4;omega
    obtain ⟨i,a,t⟩ := saturated_law _ 3 (four_names_law _ p) r (show 3<4 by decide)
    have s : i<4 := a
    have u : f i=3 := t
    have v : f i<n := b _ (show i<8 by omega)
    omega
  · intro h
    exact ⟨KeyReply,fun i e => Nat.lt_of_lt_of_le (key_reply_law.1 i e) h,key_reply_law.2⟩

theorem challenge_law : ChallengeLaw := by
  exact ⟨List.Perm.refl _,rfl⟩

theorem decision_law : DecisionLaw := by
  intro r s
  unfold Separates each orB notB sameN eqB lit
  simp only [List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true',
    decide_eq_false_iff_not]
  constructor
  · intro p i j a b e
    exact (p i a j b).resolve_right (fun q=>q e)
  · intro p i a j b
    by_cases e : Questions s i=Questions s j
    · exact Or.inl (p i j a b e)
    · exact Or.inr e

private theorem joined {a b : History} (x : everyRow a LocalCost=true)
    (y : everyRow b LocalCost=true) : everyRow (a++b) LocalCost=true := by
  unfold everyRow
  rw [List.all_append]
  exact (Bool.and_eq_true _ _).mpr ⟨x,y⟩

private theorem cost_0 : everyRow [[],[],[],[2,4],[],[1],[0],[],[],[1,4],[0,4],[],[0,1,5],[],[],[0,1,4]] LocalCost=true := by
  rfl

private theorem cost_1 : everyRow [[],[2],[0,2,6],[],[0,3],[],[],[0,2],[0],[],[],[0,2,4],[],[0,1],[],[]] LocalCost=true := by
  rfl

private theorem cost_2 : everyRow [[],[1,2,7],[2],[],[1,3],[],[],[1,2],[1],[],[],[1,2,4],[],[],[0,1],[]] LocalCost=true := by
  rfl

private theorem cost_3 : everyRow [[2,3],[],[],[],[],[1,2,3],[0,2,3],[],[],[1,2],[0,2],[],[0,1,3],[],[],[0,1,2]] LocalCost=true := by
  rfl

private theorem cost_4 : everyRow [[],[4,7],[4,6],[],[5],[],[],[4],[4,5],[],[],[],[],[1,4,5],[0,4,5],[]] LocalCost=true := by
  rfl

private theorem cost_5 : everyRow [[6],[],[],[2,4,6],[],[],[0,6],[],[],[4],[0,4,6],[],[0,5],[],[],[0,4]] LocalCost=true := by
  rfl

private theorem cost_6 : everyRow [[7],[],[],[2,4,7],[],[1,7],[],[],[],[1,4,7],[4],[],[1,5],[],[],[1,4]] LocalCost=true := by
  rfl

private theorem cost_7 : everyRow [[],[2,7],[2,6],[],[3],[],[],[2],[],[],[],[2,4],[],[1],[0],[]] LocalCost=true := by
  rfl

private theorem cost_8 : everyRow [[],[7],[6],[],[3,5],[],[],[],[5],[],[],[4],[],[1,5],[0,5],[]] LocalCost=true := by
  rfl

private theorem cost_9 : everyRow [[3,6],[],[],[2,6],[],[3],[0,3,6],[],[],[],[0,6],[],[0,3,5],[],[],[0]] LocalCost=true := by
  rfl

private theorem cost_10 : everyRow [[3,7],[],[],[2,7],[],[1,3,7],[3],[],[],[1,7],[],[],[1,3,5],[],[],[1]] LocalCost=true := by
  rfl

private theorem cost_11 : everyRow [[],[2,3,7],[2,3,6],[],[],[],[],[2,3],[3],[],[],[2],[],[1,3],[0,3],[]] LocalCost=true := by
  rfl

private theorem cost_12 : everyRow [[5,6,7],[],[],[4,6,7],[],[5,7],[5,6],[],[],[4,5,7],[4,5,6],[],[],[],[],[4,5]] LocalCost=true := by
  rfl

private theorem cost_13 : everyRow [[],[6,7],[],[],[3,5,6],[],[],[6],[5,6],[],[],[4,6],[],[5],[0,5,6],[]] LocalCost=true := by
  rfl

private theorem cost_14 : everyRow [[],[],[6,7],[],[3,5,7],[],[],[7],[5,7],[],[],[4,7],[],[1,5,7],[5],[]] LocalCost=true := by
  rfl

private theorem cost_15 : everyRow [[3,6,7],[],[],[2,6,7],[],[3,7],[3,6],[],[],[7],[6],[],[3,5],[],[],[]] LocalCost=true := by
  rfl

theorem after_law : AfterLaw := by
  unfold AfterLaw
  rw [recorded]
  exact (joined (joined (joined (joined cost_0 cost_1) (joined cost_2 cost_3)) (joined (joined cost_4 cost_5) (joined cost_6 cost_7))) (joined (joined (joined cost_8 cost_9) (joined cost_10 cost_11)) (joined (joined cost_12 cost_13) (joined cost_14 cost_15))))

theorem late_choice_law : LateChoiceLaw := by
  intro z h
  have t : Origins z∈Panels := List.mem_map.mpr ⟨z,(words_law 8 z).mpr h,rfl⟩
  have a : everyRow Panels LocalCost=true := after_law
  exact List.all_eq_true.mp a _ t

private theorem menu_check {s : Row} (h : s∈AllPairsToAsk) : Legal s ∧ s.length=2 := by
  have table : everyRow AllPairsToAsk (fun v=>andB (sameN (total v) two)
    (each v (fun i=>andB (lessB 0 i) (lessB i 8))))=true := rfl
  obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp table s h)
  refine ⟨?_,show s.length=2 from of_decide_eq_true a⟩
  intro i p
  have t := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp b i p)
  have f : 0<i := of_decide_eq_true t.1
  have g : i<8 := of_decide_eq_true t.2
  change 1≤i ∧ i≤7
  omega

theorem new_order_law : NewOrderLaw := by
  intro z h
  have p : LocalCost (Origins z)=true := late_choice_law _ h
  unfold LocalCost andB at p
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at p
  obtain ⟨s,e,q⟩ := List.any_eq_true.mp p.2.2.2
  have good := menu_check e
  exact ⟨s,good.1,Nat.le_of_eq good.2,(decision_law _ _).mp q⟩

theorem test_lines_law : TestLinesLaw := by
  exact ⟨rfl,rfl⟩

private theorem in_lines (a : Nat) (p : 1≤a) (q : a≤7) : a∈lines := by
  have d : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  rcases d with h|h|h|h|h|h|h <;> subst a <;> decide

theorem fixed_law : FixedLaw := by
  intro s h
  constructor
  · intro p
    apply (decision_law _ _).mpr
    intro i j hi hj eq
    have v : i<8 := List.mem_range.mp hi
    have w : j<8 := List.mem_range.mp hj
    by_cases ne : i=Opp j
    · have t : RateCheck=true := test_lines_law.1
      have step := List.all_eq_true.mp t j hj
      cases s with
      | nil =>
        have y := (colors_law _).mp p 0 1
          (show Ordinary 0 1 from by change 0<8 ∧ 1<8 ∧ 0≠1 ∧ 0≠7-1;decide)
        exact (y rfl).elim
      | cons a s =>
        have z := h a (List.mem_cons_self ..)
        have d := List.all_eq_true.mp step a (in_lines a z.1 z.2)
        subst i
        change Digit (Rate (Opp j) a)+2*readPanel (Rate (Opp j)) s=
          Digit (Rate j a)+2*readPanel (Rate j) s at eq
        change flipReply (Rate j a) (Rate (Opp j) a)=true at d
        cases u : Rate j a <;> cases k : Rate (Opp j) a <;>
          rw [u,k] at d eq <;> first | contradiction | simp [Digit,choose,one,zero] at eq;omega
    · obtain ⟨z,a,b⟩ := (encounter_law _ _).mpr ⟨v,w,ne⟩
      exact p z i j a b eq
  · intro p
    intro z i j a b e
    exact (decision_law _ _).mp p _ _ (List.mem_range.mpr a.1) (List.mem_range.mpr b.1) e

theorem three_needed_law : ThreeNeededLaw := by
  intro s h ok
  have f : Separates Universe s=true := (fixed_law s h).mp ok
  have d : PairBlock=true := test_lines_law.2
  change 3≤s.length
  cases s with
  | nil => exact (show Separates Universe []≠true by decide) f |>.elim
  | cons a s =>
    have q := h a (List.mem_cons_self ..)
    have g := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp d a (in_lines a q.1 q.2))
    cases s with
    | nil =>
      have x : (!Separates Universe [a])=true := g.1
      rw [f] at x;contradiction
    | cons b s =>
      have u := h b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have x : (!Separates Universe [a,b])=true := List.all_eq_true.mp g.2 b (in_lines b u.1 u.2)
      cases s with
      | nil => rw [f] at x;contradiction
      | cons _ _ => simp

theorem best_law : BestLaw := by
  rfl

theorem delivery_law : DeliveryLaw := by
  obtain ⟨a,b,c⟩ := census_law
  unfold DeliveryLaw both eqN SizeTally Events
  unfold eqN at a b c
  rw [a,b,c]
  exact ⟨rfl,rfl⟩

end TheCallback
