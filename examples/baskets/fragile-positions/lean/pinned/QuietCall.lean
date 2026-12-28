import TheCallback

/-! The question alone as a public observation. -/
namespace QuietCall
open RunNames LineItems BlindTables SecondPeak OneMoreBit CallSheet TwoAtTheTill FiveFaces BeforeTheTrip TheCallback

def requestList (v : History) (f : Row → Nat) : Row := v.map f
def receiptCounts : Row := [4,4,4,4,6,6]
def audited (r : Row) := r == receiptCounts
def oldCounts : Row := [2,2,0,0,0,0,2,2]
def twelveCode := 4
def otherCode := 5
def validQuestion (q : Row) := q.all (fun a=>decide (1≤a ∧ a≤7))
def sameList (r s : Row) := r=s

def Splits : Row → Nat → Bool :=
fun r a => Separates r (oneLine a)

def OneCode : Row → Nat :=
fun r => choose (andB (Splits r one) (notB (Splits r four))) one
  (choose (andB (Splits r two) (notB (Splits r one))) two three)

def Route : Row → Nat :=
fun r => choose (lessB (total r) two) zero
  (choose (sameN (total r) two) (OneCode r)
     (choose (Separates r (askTwo one two)) twelveCode otherCode))

def Panel : Nat → Row :=
fun t => chooseRow (sameN t zero) noneR
  (chooseRow (sameN t one) (oneLine one)
   (chooseRow (sameN t two) (oneLine two)
    (chooseRow (sameN t three) (oneLine four)
     (chooseRow (sameN t twelveCode) (askTwo one two) (askTwo four seven)))))

def Pick : Row → Row :=
fun r => Panel (Route r)

def OldThree : Row → Bool :=
fun r => andB (sameN (total r) two)
   (andB (notB (Splits r one)) (andB (notB (Splits r two)) (Splits r three)))

def Groups : Nat → History :=
fun i => profiles Origins (surround (Protected i) two)

def Seen : Nat → Row :=
fun i => mapN (hits (requestList (Groups i) Route)) (indices six)

def OldHits : Nat → Nat :=
fun i => nrows (Groups i) OldThree

def CheckOne : Row → Bool :=
fun r => andB (lessB (Route r) six)
   (andB (validQuestion (Pick r)) (andB (Separates r (Pick r))
      (sameN (total (Pick r)) (minus (total r) one))))

def Day : Nat → Bool :=
fun i => andB (audited (Seen i)) (everyRow (Groups i) CheckOne)

def NeedsPair : Nat → Nat → Bool :=
fun a b => listed Panels (fun r => andB (sameN (total r) two)
   (andB (notB (Splits r a)) (notB (Splits r b))))

def NeedsTwo : Nat → Nat → Bool :=
fun a b => listed Panels (fun r => andB (sameN (total r) three)
   (notB (Separates r (askTwo a b))))

def ScheduleLaw : Prop :=
eqB (belowAll eight Day) lit

def ExposureLaw : Prop :=
sameList (mapN OldHits Universe) oldCounts

def BalanceLaw : Prop :=
allN (fun i =>
  implies (ltN i eight) (sameList (Seen i) receiptCounts))

def QuestionLaw : Prop :=
allN (fun i => allWords (fun z =>
  implies (OnHold z i) (both (Legal (Pick (Origins z)))
    (both (CanAsk (Origins z) (Pick (Origins z)))
      (eqN (total (Pick (Origins z))) (minus (total (Origins z)) one))))))

def MenusLaw : Prop :=
eqB (each lines (fun a => each lines (fun d => andB (NeedsPair a d) (NeedsTwo a d)))) lit

def NoExclusionLaw : Prop :=
allN (fun i => allN (fun j =>
  implies (ltN i eight) (implies (ltN j six)
    (someWord (fun z => both (OnHold z i) (eqN (Route (Origins z)) j))))))

set_option maxHeartbeats 8000000
set_option maxRecDepth 13000

private theorem slot_0 : Day 0=true := by rfl
private theorem slot_1 : Day 1=true := by rfl
private theorem slot_2 : Day 2=true := by rfl
private theorem slot_3 : Day 3=true := by rfl
private theorem slot_4 : Day 4=true := by rfl
private theorem slot_5 : Day 5=true := by rfl
private theorem slot_6 : Day 6=true := by rfl
private theorem slot_7 : Day 7=true := by rfl

theorem schedule_law : ScheduleLaw := by
  unfold ScheduleLaw belowAll eqB lit
  change (List.all [0,1,2,3,4,5,6,7] Day)=true
  simp only [List.all_cons,slot_0,slot_1,slot_2,slot_3,slot_4,slot_5,slot_6,slot_7]
  rfl

theorem exposure_law : ExposureLaw := by
  rfl

private theorem day_ok (i : Nat) (p : i<8) :
    audited (Seen i)=true ∧ everyRow (Groups i) CheckOne=true := by
  have t : belowAll eight Day=true := schedule_law
  exact (Bool.and_eq_true _ _).mp (List.all_eq_true.mp t i (List.mem_range.mpr p))

theorem balance_law : BalanceLaw := by
  intro i p
  exact eq_of_beq (day_ok _ p).1

theorem question_law : QuestionLaw := by
  intro i z h
  have k : z∈surround (Protected i) 2 := by
    have g : i∈Origins z := ((meaning_law z i).mp h).2
    have e : mismatch (Protected i) z=2 :=
      of_decide_eq_true (show decide (mismatch (Protected i) z=2)=true from (List.mem_filter.mp g).2)
    have len : (Protected i).length=8 := List.length_map _
    exact (layer_law _ _ _).mpr ⟨Eq.trans h.2.1 len.symm,e⟩
  have a : Origins z∈Groups i := List.mem_map.mpr ⟨z,k,rfl⟩
  have q : CheckOne (Origins z)=true := List.all_eq_true.mp (day_ok i h.1).2 _ a
  unfold CheckOne andB at q
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at q
  refine ⟨?_,(decision_law _ _).mp q.2.2.1,?_⟩
  · intro j t
    exact (show 1≤j ∧ j≤7 from of_decide_eq_true (List.all_eq_true.mp q.2.1 j t))
  · unfold eqN
    exact of_decide_eq_true q.2.2.2

theorem menus_law : MenusLaw := by
  rfl

theorem no_exclusion_law : NoExclusionLaw := by
  intro i j p q
  have e : Seen i=receiptCounts := balance_law _ p
  have a : 0<hits (requestList (Groups i) Route) j := by
    have v : 0<label receiptCounts j := by
      have t : j<6 := q
      have w : belowAll 6 (fun k=>lessB 0 (label receiptCounts k))=true := rfl
      exact of_decide_eq_true (show decide (0<label receiptCounts j)=true from
        List.all_eq_true.mp w j (List.mem_range.mpr t))
    rw [← e] at v
    unfold label Seen mapN indices six at v
    have h : j<6 := q
    simpa [List.getElem?_eq_getElem,h] using v
  obtain ⟨r,mem,g⟩ := List.mem_map.mp (List.count_pos_iff.mp a)
  obtain ⟨z,h,rfl⟩ := List.mem_map.mp mem
  obtain ⟨len,d⟩ := (layer_law _ _ _).mp h
  have w : (Protected i).length=8 := List.length_map _
  refine ⟨z,⟨p,Eq.trans len w,Nat.le_of_eq d,?_⟩,g⟩
  exact all_doubles_law _ _ _ _ concrete_law.1 concrete_law.2.1 p h

end QuietCall
