import QuietCall

/-! Which line questions still hide the sender when the mixture of double errors changes? -/
namespace FragilePositions
open RunNames LineItems BlindTables SecondPeak OneMoreBit CallSheet TwoAtTheTill FiveFaces BeforeTheTrip TheCallback QuietCall

abbrev Desk := Bits → Row
def everyDesk (p : Desk → Prop) := ∀ f, p f
def someDesk (p : Desk → Prop) := ∃ f, p f
def pairLabels : History := [[7,6],[5,4],[3,2],[1,0],[7,5],[6,4],[3,1],[2,0],[7,4],[6,5],[3,0],[2,1],[7,3],[6,2],[5,1],[4,0],[7,2],[6,3],[5,0],[4,1],[7,1],[6,0],[5,3],[4,2],[7,0],[6,1],[5,2],[4,3]]
def linkRows : History := [[0,0],[2,4],[1,4],[1,3],[0,0],[2,4],[0,4],[0,3],[0,0],[2,4],[0,6],[0,1],[0,0],[1,4],[0,4],[0,3],[0,0],[1,4],[0,5],[0,2],[0,0],[1,5],[0,4],[0,3],[0,0],[1,5],[0,5],[0,2]]
def places : Row := [0,7,6,5,4,3,2,1]
def atRow (v : History) (i : Nat) := v[i]?.getD []
def joinWords (x y : Bits) := List.zipWith flipReply x y
def sameWord (x y : Bits) := x == y
def sameRequest (s t : Row) := s == t
def equalRequest (s t : Row) := s=t
def foldXor (r : Row) := r.foldr Nat.xor 0
def scaleFour (e : Nat) := e/4
def remFour (e : Nat) := e%4
def twentyEight : Nat := 28
def thirtySix : Nat := 36
def seventyTwo : Nat := 72
def twentyNine : Nat := 29
def seventyFour : Nat := 74
def seventyFive : Nat := 75
def padWord : Bits := [false,false,false,false,false,false,false,false]
def bitBlank (n : Nat) := List.replicate n false
def samples : List History := [[[0,1],[0,2],[0,3]],[[4,0],[4,2],[4,3]],[[8,0],[9,0]],[[12,0],[12,1],[12,3]],[[16,0],[17,0]],[[20,0],[21,0]],[[24,0],[24,1],[24,2]]]
def atSamples (t : Nat) : History := samples[t]?.getD []

def Errors : Row :=
indices twentyEight

def BadPositions : Nat → Row :=
fun e => atRow pairLabels e

def Marks : Nat → Bits :=
fun e => readQ places (containsN (BadPositions e))

def Delivered : Nat → Nat → Bits :=
fun i e => joinWords (Protected i) (Marks e)

def GroupId : Nat → Nat :=
fun e => successor (scaleFour e)

def RootSlot : Nat → Nat :=
fun e => timesN four (scaleFour e)

def Back : Nat → Nat :=
fun e => addN (RootSlot e) (choose (sameN (remFour e) three) one zero)

def LeftId : Nat → Nat :=
fun e => label (atRow linkRows e) zero

def RightId : Nat → Nat :=
fun e => label (atRow linkRows e) one

def Channel : Bits → Nat :=
fun z => foldXor (selectN lines (fun a => atB z (minus eight a)))

def PairsCover : Bool :=
andB (sameN (total Errors) twentyEight)
  (eachWord (surround padWord two) (fun x =>
    sameN (countIf Errors (fun e => sameWord (Marks e) x)) one))

def Traces : Nat → Bool :=
fun e => andB (sameN (foldXor (BadPositions e)) (GroupId e))
  (belowAll eight (fun i =>
   andB (sameN (mismatch (Protected i) (Delivered i e)) two)
    (sameN (Channel (Delivered i e)) (GroupId e))))

def JoinCheck : Nat → Bool :=
fun e => andB (lessB (LeftId e) eight) (andB (lessB (RightId e) eight)
   (andB (lessB (Back e) twentyEight) (andB (lessB (RootSlot e) twentyEight)
    (andB (sameN (Back (Back e)) (RootSlot e))
     (sameWord (Delivered (LeftId e) e) (Delivered (RightId e) (Back e)))))))

def ConstantError : Desk → Prop :=
fun f => allN (fun i => allN (fun e => implies (ltN i eight) (implies (ltN e twentyEight)
    (equalRequest (f (Delivered i e)) (f (Delivered zero e))))))

def Grouped : Desk → Prop :=
fun f => allN (fun i => allN (fun e => implies (ltN i eight) (implies (ltN e twentyEight)
    (equalRequest (f (Delivered i e)) (f (Delivered zero (RootSlot e)))))))

def Light : Nat → Bool :=
fun t => orB (sameN t three) (orB (sameN t five) (sameN t six))

def Tariff : Nat → Nat :=
fun e => choose (Light (GroupId e)) two three

def UseGroup : Nat → Row :=
fun t => chooseRow (sameN t three) (askTwo one four)
    (chooseRow (Light t) (askTwo one two) (askThree one two four))

def FromWire : Desk :=
fun z => UseGroup (Channel z)

def LocalCall : Desk :=
fun z => Pick (Origins z)

def WorksAt : Bits → Row → Prop :=
fun z s => both (Legal s) (CanAsk (Origins z) s)

def Honors : Desk → Prop :=
fun f => allN (fun i => allN (fun e => implies (ltN i eight) (implies (ltN e twentyEight)
  (WorksAt (Delivered i e) (f (Delivered i e))))))

def CountAt : Desk → Nat → Nat → Nat :=
fun f i e => total (f (Delivered i e))

def Bill : Desk → Nat → Nat :=
fun f i => SumOver Errors (CountAt f i)

def Visible : Desk → Nat → Row → Lamp :=
fun f i s e => sameRequest (f (Delivered i e)) s

def WeightOf : Nat → View → Lamp → Nat :=
fun n w b => SumOver (indices n) (fun e => choose (b e) (w e) zero)

def Hides : Desk → View → Prop :=
fun f w => allN (fun i => implies (ltN i eight) (allRows (fun s =>
  eqN (WeightOf twentyEight w (Visible f i s)) (WeightOf twentyEight w (Visible f zero s)))))

def EveryMix : Desk → Prop :=
fun f => allMap (fun w => Hides f w)

def Uneven : View → Prop :=
fun w => both (allN (fun e => implies (ltN e twentyEight) (ltN zero (w e))))
  (someN (fun e => someN (fun k => both (ltN e twentyEight) (both (ltN k twentyEight)
    (neN (w e) (w k))))))

def AllUneven : Desk → Prop :=
fun f => allMap (fun w => implies (Uneven w) (Hides f w))

def Offset : Nat → View :=
fun m e => addN (power e) (timesN (power twentyEight) m)

def Extra : Nat → View :=
fun k e => choose (sameN e k) two one

def WeightedBill : Desk → View → Nat → Nat :=
fun f w i => SumOver Errors (fun e => timesN (w e) (CountAt f i e))

def Single : View :=
fun _ => one

def UpperMass : View → Nat :=
fun w => SumOver Errors (fun e => choose (Light (GroupId e)) zero (w e))

def OptimalCost : View → Nat :=
fun w => addN (timesN two (SumOver Errors w)) (UpperMass w)

def MatchesAll : Nat → Row → Bool :=
fun t s => everyRow (atSamples t) (fun r =>
   Separates (Origins (Delivered (label r one) (label r zero))) s)

def Admissible : Nat → Bool :=
fun t => everyRow (atSamples t) (fun r =>
   andB (lessB (label r one) eight) (andB (lessB (label r zero) twentyEight)
    (sameN (scaleFour (label r zero)) t)))

def Refutation : Nat → Bool :=
fun t => andB (notB (MatchesAll t noneR))
  (each lines (fun a => andB (notB (MatchesAll t (oneLine a)))
   (orB (Light (successor t)) (each lines (fun d => notB (MatchesAll t (askTwo a d)))))))

def BandOK : Nat → Bool :=
fun t => andB (Admissible t) (Refutation t)

def Verified : Bits → Row → Bool :=
fun z s => andB (validQuestion s) (Separates (Origins z) s)

def Screen : Nat → Bool :=
fun e => andB (sameN (total (UseGroup (GroupId e))) (Tariff e))
   (belowAll eight (fun i => Verified (Delivered i e) (UseGroup (GroupId e))))

def EqualPrice : Desk → Nat → Prop :=
fun f n => allN (fun i => implies (ltN i eight) (eqN (Bill f i) n))

def LeastPrice : View → Nat → Prop :=
fun w n => both (someDesk (fun f => both (Honors f)
  (both (Hides f w) (EqualPrice f n)))) (everyDesk (fun f => allN (fun i =>
    implies (Honors f) (implies (Hides f w) (implies (ltN i eight) (leN n (Bill f i)))))))

def BumpCheck : Nat → Bool :=
fun i => belowAll six (fun j =>
    sameN (WeightOf twentyEight (Extra eight) (Visible LocalCall i (Panel j)))
          (WeightOf twentyEight (Extra eight) (Visible LocalCall zero (Panel j))))

def RouteCheck : Nat → Bool :=
fun i => andB (sameN (Bill LocalCall i) thirtySix)
   (belowAll twentyEight (fun e => lessB (Route (Origins (Delivered i e))) six))

def InvoicePrice : Desk → Nat → Prop :=
fun f n => both (Honors f) (both (EqualPrice f n) (everyDesk (fun g =>
    allN (fun i => implies (Honors g) (implies (ltN i eight) (leN n (Bill g i)))))))

def PairsCoverLaw : Prop :=
eqB PairsCover lit

def TraceCheckLaw : Prop :=
eqB (belowAll twentyEight Traces) lit

def JoinCheckLaw : Prop :=
eqB (belowAll twentyEight JoinCheck) lit

def TraceLaw : Prop :=
allN (fun i => allN (fun e =>
  implies (ltN i eight) (implies (ltN e twentyEight)
  (both (OnHold (Delivered i e) i) (eqN (Channel (Delivered i e)) (GroupId e))))))

def GroupLaw : Prop :=
everyDesk (fun f =>
  iffP (ConstantError f) (Grouped f))

def CompleteLaw : Prop :=
allN (fun i => allWords (fun z =>
  iffP (OnHold z i) (both (ltN i eight)
     (someN (fun e => both (ltN e twentyEight) (eqB (sameWord (Delivered i e) z) lit))))))

def OffsetLaw : Prop :=
allN (fun m =>
  Uneven (Offset m))

def PlaceLaw : Prop :=
allN (fun n => allLamps (fun b =>
  ltN (WeightOf n power b) (power n)))

def DetectLaw : Prop :=
allN (fun m => allLamps (fun b =>
  allLamps (fun a => implies (eqN (WeightOf twentyEight (Offset m) b) (WeightOf twentyEight (Offset m) a))
    (allN (fun e => implies (ltN e twentyEight) (eqB (b e) (a e)))))))

def MaskLaw : Prop :=
everyDesk (fun f =>
  iffP (EveryMix f) (ConstantError f))

def OffsetTestLaw : Prop :=
everyDesk (fun f => allN (fun m =>
  iffP (Hides f (Offset m)) (EveryMix f)))

def EveryUnevenLaw : Prop :=
everyDesk (fun f =>
  iffP (AllUneven f) (EveryMix f))

def ObstructionLaw : Prop :=
eqB (belowAll seven BandOK) lit

def ScreenLaw : Prop :=
eqB (belowAll twentyEight Screen) lit

def CannotShortenLaw : Prop :=
allN (fun t => allRows (fun s =>
  implies (ltN t seven) (implies (Legal s) (implies (eqB (MatchesAll t s) lit)
     (leN (choose (Light (successor t)) two three) (total s))))))

def PointwiseLaw : Prop :=
everyDesk (fun f => allN (fun i => allN (fun e =>
  implies (Honors f) (implies (EveryMix f) (implies (ltN i eight)
   (implies (ltN e twentyEight) (leN (Tariff e) (CountAt f i e))))))))

def DispatchLaw : Prop :=
both (Honors FromWire) (EveryMix FromWire)

def AchievedLaw : Prop :=
allN (fun i => allN (fun e =>
  implies (ltN i eight) (implies (ltN e twentyEight) (eqN (CountAt FromWire i e) (Tariff e)))))

def LowerLaw : Prop :=
everyDesk (fun f => allN (fun i => allMap (fun w =>
  implies (Honors f) (implies (EveryMix f) (implies (ltN i eight)
    (leN (OptimalCost w) (WeightedBill f w i)))))))

def ExactLaw : Prop :=
allMap (fun w => allN (fun i =>
  implies (ltN i eight) (eqN (WeightedBill FromWire w i) (OptimalCost w))))

def SeventyTwoLaw : Prop :=
both (EqualPrice FromWire seventyTwo) (everyDesk (fun f => allN (fun i =>
    implies (Honors f) (implies (AllUneven f) (implies (ltN i eight) (leN seventyTwo (Bill f i)))))))

def DemandingLaw : Prop :=
allN (fun m =>
  LeastPrice (Offset m) seventyTwo)

def CounterDataLaw : Prop :=
eqB (belowAll eight BumpCheck) lit

def LocalDataLaw : Prop :=
eqB (belowAll eight RouteCheck) lit

def LocalFloorLaw : Prop :=
everyDesk (fun f => allN (fun i => allN (fun e =>
  implies (Honors f) (implies (ltN i eight) (implies (ltN e twentyEight)
    (leN (CountAt LocalCall i e) (CountAt f i e)))))))

def ThirtySixLaw : Prop :=
InvoicePrice LocalCall thirtySix

def BumpLaw : Prop :=
both (Uneven (Extra eight)) (Hides LocalCall (Extra eight))

def CounterLaw : Prop :=
LeastPrice (Extra eight) thirtySix

def FailureLaw : Prop :=
both (eqN (WeightOf twentyEight (Extra zero) (Visible LocalCall zero noneR)) five)
    (both (eqN (WeightOf twentyEight (Extra zero) (Visible LocalCall one noneR)) four)
     (deny (Hides LocalCall (Extra zero))))

def ExamplesLaw : Prop :=
both (eqN (SumOver Errors (Extra eight)) twentyNine)
   (both (eqN (OptimalCost (Extra eight)) seventyFour)
    (both (eqN (OptimalCost (Extra zero)) seventyFive)
       (eqN (WeightedBill LocalCall (Extra eight) zero) (successor thirtySix))))

def SpreadLaw : Prop :=
allN (fun m => allN (fun e =>
  implies (ltN e twentyEight)
  (both (ltN (timesN (power twentyEight) m) (Offset m e))
    (ltN (Offset m e) (timesN (power twentyEight) (successor m))))))



set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

private theorem first_aux {n : Nat} {p : Nat → Bool} (h : belowAll n p=true)
    (i : Nat) (a : i<n) : p i=true :=
  List.all_eq_true.mp h i (List.mem_range.mpr a)

private theorem both_ok {p q : Bool} (t : andB p q=true) : p=true ∧ q=true :=
  (Bool.and_eq_true _ _).mp t

private theorem from_nat {i j : Nat} (h : sameN i j=true) : i=j := of_decide_eq_true h
private theorem from_word {x y : Bits} (p : sameWord x y=true) : x=y := eq_of_beq p

theorem pairs_cover_law : PairsCoverLaw := by
  rfl

theorem trace_check_law : TraceCheckLaw := by
  rfl

theorem join_check_law : JoinCheckLaw := by
  rfl

private theorem plain_width (i : Nat) : (Protected i).length=8 := List.length_map _

private theorem width_event (i e : Nat) : (Delivered i e).length=8 := by
  unfold Delivered joinWords Marks readQ
  rw [List.length_zipWith,List.length_map,plain_width];rfl

theorem trace_law : TraceLaw := by
  intro i e hi he
  have b : Traces e=true := first_aux (p:=Traces) (n:=28) trace_check_law _ he
  have t := both_ok (first_aux (both_ok b).2 i hi)
  refine ⟨(meaning_law _ _).mpr ⟨width_event _ _,?_⟩,from_nat t.2⟩
  exact List.mem_filter.mpr ⟨List.mem_range.mpr hi,t.1⟩

private theorem bind_event {f : Desk} (p : ConstantError f) (e : Nat) (h : e<28) :
    Back e<28 ∧ Back (Back e)=RootSlot e ∧
    f (Delivered 0 e)=f (Delivered 0 (Back e)) := by
  have t := first_aux (n:=28) (p:=JoinCheck) join_check_law e h
  unfold JoinCheck andB at t
  simp only [Bool.and_eq_true] at t
  obtain ⟨a,b,c,_,d,w⟩ := t
  have v : Back e<28 := of_decide_eq_true c
  have l : LeftId e<8 := of_decide_eq_true a
  have k : RightId e<8 := of_decide_eq_true b
  exact ⟨v,from_nat d,(Eq.symm (p _ _ l h)).trans
    ((congrArg f (from_word w)).trans (p _ _ k v))⟩

theorem group_law : GroupLaw := by
  intro f
  constructor
  · intro p i e hi he
    obtain ⟨b,t,q⟩ := bind_event p e he
    have r := (bind_event p _ b).2.2
    rw [t] at r
    exact (Eq.trans (p _ _ hi he) (q.trans r))
  · intro p i e hi he
    exact Eq.trans (p _ _ hi he) (Eq.symm (p 0 e (show 0<8 by decide) he))

private theorem flipped (x z : Bits) (len : x.length=z.length) :
    (joinWords x z).length=x.length ∧
    mismatch (bitBlank x.length) (joinWords x z)=mismatch x z ∧ joinWords x (joinWords x z)=z := by
  induction x generalizing z with
  | nil => cases z <;> simp_all [joinWords,bitBlank,mismatch]
  | cons b x ih =>
    cases z with
    | nil => simp at len
    | cons c z =>
      simp at len
      obtain ⟨e,r,g⟩ := ih z len
      unfold joinWords at *
      unfold bitBlank at *
      cases b <;> cases c <;> simp [List.replicate_succ,mismatch,flipReply,e,r,g]

theorem complete_law : CompleteLaw := by
  intro i z
  constructor
  · intro h
    have t : i∈Origins z := ((meaning_law _ _).mp h).2
    have m := from_nat (List.mem_filter.mp t).2
    have l : (Protected i).length=z.length := (plain_width _).trans (Eq.symm h.2.1)
    obtain ⟨u,v,g⟩ := flipped _ _ l
    rw [plain_width] at u v
    have b := (layer_law padWord 2 (joinWords (Protected i) z)).mpr ⟨u, v.trans m⟩
    have a := from_nat (List.all_eq_true.mp (both_ok (show PairsCover=true from pairs_cover_law)).2 _ b)
    have f : ((Errors.filter (fun e=>sameWord (Marks e) (joinWords (Protected i) z)))).length=1 := a
    obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos
      (Nat.lt_of_lt_of_eq (show 0<1 by decide) f.symm))
    obtain ⟨k,w⟩ := List.mem_filter.mp he
    refine ⟨h.1,e,List.mem_range.mp k,?_⟩
    change sameWord (joinWords (Protected i) (Marks e)) z=true
    rw [from_word w,g]
    exact beq_self_eq_true z
  · rintro ⟨p,e,b,m⟩
    exact (from_word m) ▸ (trace_law _ _ p b).1

private theorem sumJoin (u v : Row) : mass (u++v)=mass u+mass v := by
  induction u with
  | nil => exact (Nat.zero_add _).symm
  | cons a s ih => simp only [List.cons_append,mass,ih,Nat.add_assoc]

private theorem grow (n : Nat) (w : View) (b : Lamp) :
    WeightOf (n+1) w b=WeightOf n w b+(if b n then w n else 0) := by
  unfold WeightOf SumOver mapN indices
  rw [List.range_succ,List.map_append,sumJoin,List.map_singleton,mass,mass,Nat.add_zero]
  rfl

theorem offset_law : OffsetLaw := by
  intro m
  constructor
  · intro e _
    change 0<2^e+2^28*m
    have h := Nat.two_pow_pos e
    omega
  · refine ⟨0,1,show 0<28 by decide,show 1<28 by decide,?_⟩
    change 1+2^28*m≠2+2^28*m
    omega

theorem place_law : PlaceLaw := by
  intro n b
  change WeightOf n power b<2^n
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [grow,Nat.pow_succ]
    change WeightOf n power b+(if b n then 2^n else 0)<2^n*2
    split <;> omega

private theorem readPower (n : Nat) (b a : Lamp)
    (p : WeightOf n power b=WeightOf n power a) :
    ∀ e,e<n → b e=a e := by
  induction n with
  | zero => intro e h;omega
  | succ n ih =>
    rw [grow,grow] at p
    have l : WeightOf n power b<power n := place_law _ _
    have r : WeightOf n power a<power n := place_law _ _
    have h : b n=a n := by
      cases v : b n <;> cases u : a n <;> simp [u,v] at p <;> first | rfl | omega
    rw [h] at p
    intro e he
    by_cases eq : e=n
    · subst e;exact h
    exact ih (Nat.add_right_cancel p) e (by omega)

private theorem remainder (m n : Nat) (b : Lamp) :
    WeightOf n (Offset m) b = WeightOf n power b + power 28*(m*WeightOf n Single b) := by
  induction n with
  | zero => change 0=0+power 28*(m*0);simp
  | succ n ih =>
    rw [grow,grow,grow,ih]
    change WeightOf n power b + power 28*(m*WeightOf n Single b) +
      (if b n then power n + power 28*m else 0) = WeightOf n power b +
      (if b n then power n else 0)+power 28*(m*(WeightOf n Single b+(if b n then 1 else 0)))
    split
    · rw [Nat.mul_add,Nat.mul_one,Nat.mul_add];omega
    · simp

theorem detect_law : DetectLaw := by
  intro m b a t
  have p : WeightOf 28 (Offset m) b=WeightOf 28 (Offset m) a := t
  rw [remainder,remainder] at p
  have h := congrArg (fun x=>x%power 28) p
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (show WeightOf 28 power b<power 28 from place_law _ _),
    Nat.mod_eq_of_lt (show WeightOf 28 power a<power 28 from place_law _ _)] at h
  exact readPower _ _ _ h

private theorem one_mix {f : Desk} {m : Nat} (t : Hides f (Offset m)) :
    ConstantError f := by
  intro i e hi he
  have p := detect_law m _ _ (t i hi (f (Delivered 0 e))) e he
  change (f (Delivered i e) == f (Delivered 0 e))=
    (f (Delivered 0 e) == f (Delivered 0 e)) at p
  rw [beq_self_eq_true] at p
  exact eq_of_beq p

private theorem all_mix {f : Desk} (p : ConstantError f) : EveryMix f := by
  intro w i hi s
  unfold WeightOf SumOver mapN Visible eqN
  apply congrArg mass
  apply List.map_congr_left
  intro e h
  rw [show f (Delivered i e)=f (Delivered zero e) from p i e hi (List.mem_range.mp h)]

theorem mask_law : MaskLaw := by
  intro f
  exact ⟨fun h=>one_mix (h (Offset 0)),all_mix⟩

theorem offset_test_law : OffsetTestLaw := by
  intro f m
  exact ⟨fun h=>all_mix (one_mix h),fun h=>h _⟩

theorem every_uneven_law : EveryUnevenLaw := by
  intro f
  exact ⟨fun h=>all_mix (one_mix (h _ (offset_law 1))),fun h w _=>h w⟩

theorem obstruction_law : ObstructionLaw := by
  rfl

theorem screen_law : ScreenLaw := by
  rfl

private theorem line_known (a : Nat) (b : 1≤a) (c : a≤7) : a∈lines := by
  have d : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  rcases d with e|e|e|e|e|e|e <;> subst a <;> decide

theorem cannot_shorten_law : CannotShortenLaw := by
  intro t s h l p
  have a : BandOK t=true := first_aux (p:=BandOK) (n:=7) obstruction_law _ h
  obtain ⟨none,rest⟩ := both_ok (both_ok a).2
  change MatchesAll t s=true at p
  change (if Light (t+1) then 2 else 3) ≤ s.length
  cases s with
  | nil =>
    change (!MatchesAll t [])=true at none
    rw [p] at none;contradiction
  | cons x r =>
    have v := l x (List.mem_cons_self ..)
    obtain ⟨bad,b⟩ := both_ok (List.all_eq_true.mp rest x (line_known x v.1 v.2))
    cases r with
    | nil =>
      change (!MatchesAll t [x])=true at bad
      rw [p] at bad;contradiction
    | cons y s =>
      have w := l y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      cases s with
      | nil =>
        rcases (Bool.or_eq_true _ _).mp b with u|u
        · change Light (t+1)=true at u
          rw [u];exact Nat.le_refl 2
        · have a : (!MatchesAll t [x,y])=true :=
            List.all_eq_true.mp u y (line_known y w.1 w.2)
          rw [p] at a;contradiction
      | cons _ _ => simp only [List.length_cons];split <;> omega

private theorem matching {f : Desk} (h : Honors f) (p : EveryMix f) (t : Nat) (k : t<7) :
    MatchesAll t (f (Delivered 0 (4*t)))=true := by
  have v : BandOK t=true := first_aux (p:=BandOK) (n:=7) obstruction_law _ k
  have g := (group_law f).mp ((mask_law _).mp p)
  apply List.all_eq_true.mpr
  intro r q
  obtain ⟨a,b⟩ := both_ok (List.all_eq_true.mp (both_ok v).1 _ q)
  have x : label r 1<8 := of_decide_eq_true a
  have y : label r 0<28 := of_decide_eq_true (both_ok b).1
  have d : scaleFour (label r 0)=t := from_nat (both_ok b).2
  have e : f (Delivered (label r 1) (label r 0))=f (Delivered 0 (4*scaleFour (label r 0))) :=
    g _ _ x y
  rw [d] at e
  have u := (decision_law _ _).mpr (h _ _ x y).2
  rw [e] at u
  exact u

theorem pointwise_law : PointwiseLaw := by
  intro f i e h p a b
  have n : e<28 := b
  have t : scaleFour e<7 := by change e/4<7;omega
  have g : f (Delivered i e)=f (Delivered 0 (4*scaleFour e)) :=
    (group_law f).mp ((mask_law _).mp p) _ _ a b
  unfold CountAt
  rw [g]
  have ls := (h i e a b).1
  rw [g] at ls
  exact cannot_shorten_law _ _ t ls (matching h p _ t)

private theorem from_request {i e : Nat} (a : i<8) (b : e<28) :
    FromWire (Delivered i e)=UseGroup (GroupId e) :=
  congrArg UseGroup (show Channel (Delivered i e)=GroupId e from (trace_law _ _ a b).2)

theorem dispatch_law : DispatchLaw := by
  constructor
  · intro i e a b
    have t := first_aux (p:=Screen) (n:=28) screen_law _ b
    have q := both_ok (first_aux (both_ok t).2 i a)
    rw [from_request a b]
    refine ⟨?_,(decision_law _ _).mp q.2⟩
    intro j m
    exact (show 1≤j ∧ j≤7 from of_decide_eq_true (List.all_eq_true.mp q.1 j m))
  · exact all_mix fun i e a b => (from_request a b).trans (from_request (i:=0) (by decide) b).symm

theorem achieved_law : AchievedLaw := by
  intro i e hi he
  unfold CountAt
  rw [from_request hi he]
  exact from_nat (both_ok (first_aux (p:=Screen) (n:=28) screen_law e he)).1

private theorem sum_lower (r : Row) (f g : View) (p : ∀ e∈r,f e≤g e) :
    SumOver r f≤SumOver r g := by
  induction r with
  | nil => exact Nat.le_refl 0
  | cons e t ih =>
    exact Nat.add_le_add (p e (List.mem_cons_self ..)) (ih fun i h=>p i (List.mem_cons_of_mem _ h))

private theorem sum_same (r : Row) (f g : View) (p : ∀ e∈r,f e=g e) :
    SumOver r f=SumOver r g := congrArg mass (List.map_congr_left p)

private theorem tariff_sum (w : View) (r : Row) :
    SumOver r (fun e=>w e*Tariff e)=2*SumOver r w +
      SumOver r (fun e=>choose (Light (GroupId e)) 0 (w e)) := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    change w a*Tariff a+SumOver r _=2*(w a+SumOver r w)+
      (choose (Light (GroupId a)) 0 (w a)+SumOver r _)
    rw [ih]
    unfold Tariff choose two three
    split <;> omega

theorem lower_law : LowerLaw := by
  intro f i w h p b
  have a : SumOver Errors (fun e=>w e*Tariff e)=OptimalCost w := tariff_sum _ _
  rw [← a]
  exact sum_lower _ _ _ (fun e q=>Nat.mul_le_mul_left _ (pointwise_law _ _ _ h p b
    (List.mem_range.mp q)))

theorem exact_law : ExactLaw := by
  intro w i hi
  have a : SumOver Errors (fun e=>w e*Tariff e)=OptimalCost w := tariff_sum _ _
  exact Eq.trans (sum_same _ _ _ (fun e q=>congrArg (fun y=>w e*y)
    (show CountAt FromWire i e=Tariff e from achieved_law _ _ hi (List.mem_range.mp q)))) a

theorem seventy_two_law : SeventyTwoLaw := by
  have t : SumOver Errors Tariff=72 := rfl
  constructor
  · intro i b
    exact Eq.trans (sum_same Errors (CountAt FromWire i) Tariff
      (fun e q=>achieved_law _ _ b (List.mem_range.mp q))) t
  · intro f i h p b
    have a : 72≤SumOver Errors Tariff := Nat.le_of_eq t.symm
    exact Nat.le_trans a (sum_lower Errors Tariff (CountAt f i)
      (fun e q=>pointwise_law _ _ _ h ((every_uneven_law _).mp p) b (List.mem_range.mp q)))

theorem demanding_law : DemandingLaw := by
  intro m
  refine ⟨⟨FromWire,dispatch_law.1,dispatch_law.2 _,seventy_two_law.1⟩,?_⟩
  intro f i h p e
  exact seventy_two_law.2 _ _ h ((every_uneven_law _).mpr ((offset_test_law _ _).mp p)) e

theorem counter_data_law : CounterDataLaw := by
  rfl

theorem local_data_law : LocalDataLaw := by
  rfl

private theorem tiny (r s : Row) (a : LocalCost r=true) (l : Legal s)
    (w : CanAsk r s) : r.length-1≤s.length := by
  obtain ⟨m,k⟩ := both_ok a
  have p : r.length<4 := of_decide_eq_true m
  have t : Separates r s=true := (decision_law _ _).mpr w
  cases s with
  | nil =>
    have e : Separates r []=lessB r.length 2 := eq_of_beq (both_ok k).1
    have q : r.length<2 := of_decide_eq_true (show decide (r.length<2)=true from Eq.trans e.symm t)
    simp;omega
  | cons j u =>
    cases u with
    | nil =>
      have g := l j (List.mem_cons_self ..)
      have m : SingleWorks r=true := List.any_eq_true.mpr
        ⟨[j],List.mem_map.mpr ⟨j,line_known _ g.1 g.2,rfl⟩,t⟩
      have e : SingleWorks r=lessB r.length 3 := eq_of_beq (both_ok (both_ok k).2).1
      have q : r.length<3 := of_decide_eq_true (show decide (r.length<3)=true from Eq.trans e.symm m)
      simp;omega
    | cons _ _ => simp only [List.length_cons];omega

theorem local_floor_law : LocalFloorLaw := by
  intro f i e h a b
  have p := (trace_law i e a b).1
  have q : LocalCost (Origins (Delivered i e))=true :=
    late_choice_law (Delivered i e) p.2.1
  have k := (question_law i _ p).2.2
  have r := h i e a b
  exact Nat.le_trans (Nat.le_of_eq k) (tiny _ _ q r.1 r.2)

theorem thirty_six_law : ThirtySixLaw := by
  have t : EqualPrice LocalCall 36 := by
    intro i a
    exact from_nat (both_ok (first_aux (n:=8) (p:=RouteCheck) local_data_law i a)).1
  refine ⟨?_,t,?_⟩
  · intro i e a b
    have w := question_law _ _ (trace_law _ _ a b).1
    exact ⟨w.1,w.2.1⟩
  · intro g i h a
    have e : Bill LocalCall i=36 := t i a
    exact Nat.le_trans (Nat.le_of_eq e.symm)
      (sum_lower Errors (CountAt LocalCall i) (CountAt g i)
       (fun k v=>local_floor_law _ _ _ h a (List.mem_range.mp v)))

private theorem no_request {s : Row} (q : ¬∃ j,j<6 ∧ Panel j=s) (i : Nat) (a : i<8) :
    WeightOf 28 (Extra 8) (Visible LocalCall i s)=0 := by
  have v := (both_ok (first_aux (n:=8) (p:=RouteCheck) local_data_law i a)).2
  refine Eq.trans (sum_same Errors _ (fun _=>0) ?_) (show SumOver Errors (fun _=>0)=0 from rfl)
  intro e t
  have d : Route (Origins (Delivered i e))<6 := of_decide_eq_true
    (show decide (Route (Origins (Delivered i e))<6)=true from first_aux v e (List.mem_range.mp t))
  have h : (LocalCall (Delivered i e) == s)=false := by
    cases y : LocalCall (Delivered i e)==s with
    | false => rfl
    | true => exact (q ⟨_,d,eq_of_beq y⟩).elim
  change (if (LocalCall (Delivered i e)==s) then Extra 8 e else 0)=0
  rw [h];rfl

theorem bump_law : BumpLaw := by
  constructor
  · constructor
    · intro e _
      change 0<(if sameN e 8 then 2 else 1)
      split <;> decide
    · exact ⟨0,8,show 0<28 by decide,show 8<28 by decide,show 1≠2 by decide⟩
  · intro i a s
    by_cases u : ∃ j,j<6 ∧ Panel j=s
    · obtain ⟨j,p,rfl⟩ := u
      exact from_nat (first_aux (first_aux (p:=BumpCheck) (n:=8) counter_data_law i a) j p)
    · exact Eq.trans (no_request u i a) (no_request u 0 (by decide)).symm

theorem counter_law : CounterLaw := by
  exact ⟨⟨LocalCall,thirty_six_law.1,bump_law.2,thirty_six_law.2.1⟩,
    fun g i h _ a=>thirty_six_law.2.2 _ _ h a⟩

theorem failure_law : FailureLaw := by
  refine ⟨rfl,rfl,?_⟩
  intro p
  have x : 4=5 := p 1 (show 1<8 by decide) []
  contradiction

theorem examples_law : ExamplesLaw := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem spread_law : SpreadLaw := by
  intro m e a
  have b : 0<power e := Nat.two_pow_pos _
  have t : belowAll 28 (fun k=>lessB (power k) (power 28))=true := rfl
  have p : power e<power 28 := of_decide_eq_true
    (show decide (power e<power 28)=true from first_aux t e a)
  change power 28*m < power e+power 28*m ∧ power e+power 28*m < power 28*(m+1)
  rw [Nat.mul_succ];omega

end FragilePositions
