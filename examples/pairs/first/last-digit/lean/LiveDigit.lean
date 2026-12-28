import DigitSight

namespace LiveDigit
set_option exponentiation.threshold 2000
open Window.Nineteen Window.PrimeBand EarnedShelf.Learning
abbrev Path := Nat → Nat
abbrev Panel := Nat → Bool
abbrev Fact := Nat → Prop
def allN (f : Nat → Prop) := ∀ i,f i
def someN (f : Nat → Prop) := ∃ i,f i
def allPaths (f : Path → Prop) := ∀ v,f v
def allPanels (f : Panel → Prop) := ∀ v,f v
def allFacts (f : Fact → Prop) := ∀ v,f v
def eqN (a b : Nat) := a=b
def leN (a b : Nat) := a≤b
def ltN (a b : Nat) := a<b
def plus (a b : Nat) := a+b
def remN (a b : Nat) := a%b
def both (p q : Prop) := p ∧ q
def either (p q : Prop) := p ∨ q
def deny (p : Prop) := ¬p
def iffP (p q : Prop) := p ↔ q
def given (p q : Prop) := p → q
def checked (h : Panel) (i : Nat) := h i=true
def trial (d n : Nat) := Window.K.ways n 16 ≡ 2^1031 [MOD 19^d]
def size := Branch19.width
def valid := Branch19.valid
def notebook := Notebook
def w := west.row
def e := east.row
def joins := Branch19.nextOK
def child := Branch19.child
def high := Branch19.newest
def oldest := Branch19.older
def lastOnly := Branch19.time
def twoTests := Branch19.twoTests
def decides := DigitSight.decides
def slot := DigitSight.slot
def pair19 (n : Nat) := Seen 19 1031 n
def tests := record
def answer := Window.PrimeBand.digit
def learns := @Learns Nat
def gains (x y : Fact) := LearnsAbout Window.PrimeBand.digit x y
def knows := @Knows Nat
def third := Rivals.child
def continuation := Rivals.possible
def dropped := Rivals.dropped
def name := Rivals.name
def works := DigitSight.works
def times (i j : Nat) := i*j

def same : Path → Path → Prop :=
  fun f g => allN (fun d => eqN (f d) (g d))

def live : Nat → Nat → Prop :=
  fun d x => either (eqN x (w d)) (eqN x (e d))

def dies : Path → Nat → Nat → Prop :=
  fun f d x => both (valid (plus d 1) x) (both (deny (joins (plus d 1) x))
    (allN (fun i => given (leN i d) (eqN (remN x (size i)) (f i)))))

def tie : Nat → Prop :=
  fun d => eqN (high d (w (plus d 1))) (high d (e (plus d 1)))

def apart : Panel → Nat → Prop :=
  fun h d => someN (fun i => both (ltN i (plus d 2)) (both (checked h i)
    (deny (eqN (slot 19 i (w d)) (slot 19 i (e d))))))

def nine : Fact :=
  fun x => eqN (answer x) 9

def loss : Nat → Prop :=
  fun n => someN (fun t => both (both (leN 1 t) (ltN t 17)) (eqN (remN n 4913) (name t)))

def BaseLaw : Prop :=
  allN (fun x => iffP (valid 0 x) (both (ltN x 361) (eqN (remN x 19) 5)))

def StartLaw : Prop :=
  both (eqN (w 0) 214) (eqN (e 0) 290)

def DistinctLaw : Prop :=
  allN (fun d => deny (eqN (w d) (e d)))

def BookLaw : Prop :=
  allPaths (fun f => iffP (notebook f) (either (same f w) (same f e)))

def AnyLaw : Prop :=
  allN (fun d => someN (fun n => trial d n))

def FixedLaw : Prop :=
  allN (fun n => deny (allN (fun d => trial d n)))

def RowLaw : Prop :=
  allPaths (fun f => given (notebook f)
    (deny (someN (fun n => allN (fun d => eqN (f d) (remN n (size d)))))))

def NextLaw : Prop :=
  allN (fun d => allN (fun x => iffP (joins d x) (live d x)))

def AllLaw : Prop :=
  allN (fun d => allN (fun x => allN (fun i =>
    given (ltN x (size d)) (given (ltN i 19)
      (iffP (valid (plus d 1) (child d x i)) (joins d x))))))

def EndingsLaw : Prop :=
  allN (fun d => allN (fun y => iffP (valid (plus d 1) y)
    (someN (fun x => someN (fun i => both (live d x)
      (both (ltN i 19) (eqN (child d x i) y)))))))

def NamesLaw : Prop :=
  allN (fun d => allN (fun x => allN (fun i => allN (fun y => allN (fun j =>
    given (live d x) (given (live d y) (given (ltN i 19) (given (ltN j 19)
      (iffP (eqN (child d x i) (child d y j)) (both (eqN x y) (eqN i j)))))))))))

def LateLaw : Prop :=
  allPaths (fun f => allN (fun d => given (notebook f) (someN (fun x => dies f d x))))

def PanelLaw : Prop :=
  allPanels (fun h => allN (fun d => iffP (decides h d)
    (both (checked h (plus d 2)) (either (tie d) (apart h d)))))

def SingleLaw : Prop :=
  allN (fun d => iffP (lastOnly d) (tie d))

def OlderLaw : Prop :=
  allN (fun d => deny (oldest d))

def TwoLaw : Prop :=
  allN (fun d => twoTests d)

def DigitsLaw : Prop :=
  both (eqN (high 0 (w 1)) 14) (both (eqN (high 0 (e 1)) 2)
    (both (eqN (high 9 (w 10)) 16) (eqN (high 9 (e 10)) 16)))

def BlindLaw : Prop :=
  allN (fun n => deny (pair19 n))

def FirstLaw : Prop :=
  allN (fun n => iffP (tests 1 n) (either (eqN (remN n 17) 1) (eqN (remN n 17) 9)))

def SecondLaw : Prop :=
  allN (fun n => iffP (tests 2 n) (either (eqN (remN n 289) 52) (eqN (remN n 289) 43)))

def ThirdLaw : Prop :=
  allN (fun n => iffP (tests 3 n) (eqN (remN n 4913) 43))

def ProgressLaw : Prop :=
  both (learns (tests 1) (tests 2)) (deny (gains (tests 1) (tests 2)))

def MeaningLaw : Prop :=
  both (gains (tests 2) (tests 3)) (knows (tests 3) nine)

def OnlyLaw : Prop :=
  allN (fun d => iffP (knows (tests d) nine) (eqN d 3))

def EmptyLaw : Prop :=
  allN (fun d => given (leN 4 d) (allFacts (fun p => deny (knows (tests d) p))))

def RootsLaw : Prop :=
  allN (fun n => iffP (dropped n) (loss n))

def CopiesLaw : Prop :=
  allN (fun t => allN (fun c => given (both (leN 1 t) (ltN t 17))
    (dropped (plus (name t) (times 4913 c)))))

def RivalLaw : Prop :=
  allN (fun x => given (tests 2 x) (someN (fun n => both (tests 2 n)
    (both (deny (eqN n x)) (eqN (answer n) (answer x))))))

def OptionLaw : Prop :=
  allN (fun n => given (tests 2 n) (iffP (continuation n) (nine n)))

def ExactLaw : Prop :=
  allN (fun n => given (tests 2 n) (iffP (tests 3 n) (both (nine n) (eqN (third n) 0))))

def WireLaw : Prop :=
  allPanels (fun h => iffP (works h) (both (checked h 2)
    (either (checked h 0) (checked h 1))))

theorem base_law : BaseLaw := by
  exact Branch19.base_case

theorem start_law : StartLaw := by
  exact Window.Nineteen.starts_apart

theorem distinct_law : DistinctLaw := by
  exact Window.Nineteen.different

theorem book_law : BookLaw := by
  intro f
  constructor
  · intro H
    exact ((Window.Nineteen.exactly_two f).mp H).imp
      (fun h => fun d => congrFun h d) (fun h => fun d => congrFun h d)
  · rintro (a|b)
    · exact (Window.Nineteen.exactly_two f).mpr (.inl (funext a))
    · exact (Window.Nineteen.exactly_two f).mpr (.inr (funext b))

theorem any_law : AnyLaw := by
  exact Window.Nineteen.two_tests.1

theorem fixed_law : FixedLaw := by
  exact Window.Nineteen.no_fixed_row

theorem row_law : RowLaw := by
  exact fun _ => Window.Nineteen.cannot_represent

theorem next_law : NextLaw := by
  exact Branch19.continues

theorem all_law : AllLaw := by
  exact fun _ _ _ => Branch19.all_children

theorem endings_law : EndingsLaw := by
  exact Branch19.choices

theorem names_law : NamesLaw := by
  exact fun _ _ _ _ _ => Branch19.naming

theorem late_law : LateLaw := by
  exact fun _ d H => Branch19.late H d

theorem panel_law : PanelLaw := by
  exact DigitSight.panel

theorem single_law : SingleLaw := by
  exact Branch19.one_iff

theorem older_law : OlderLaw := by
  exact Branch19.must_see

theorem two_law : TwoLaw := by
  exact Branch19.two_always

theorem digits_law : DigitsLaw := by
  exact Branch19.digits

theorem blind_law : BlindLaw := by
  exact fun n H => Window.Nineteen.two_tests.2.1 ⟨n,H⟩

theorem first_law : FirstLaw := by
  exact Window.PrimeBand.stage1

theorem second_law : SecondLaw := by
  exact Window.PrimeBand.stage2

theorem third_law : ThirdLaw := by
  exact Window.PrimeBand.stage3

theorem progress_law : ProgressLaw := by
  exact Window.PrimeBand.progress_without_resolution

theorem meaning_law : MeaningLaw := by
  exact Window.PrimeBand.resolved_at_three

theorem only_law : OnlyLaw := by
  exact Rivals.force

theorem empty_law : EmptyLaw := by
  exact fun _ H => Rivals.past H

theorem roots_law : RootsLaw := by
  exact Rivals.dropped_iff

theorem copies_law : CopiesLaw := by
  exact Rivals.retry

theorem rival_law : RivalLaw := by
  exact Rivals.twin

theorem option_law : OptionLaw := by
  exact Rivals.test_any

theorem exact_law : ExactLaw := by
  exact Rivals.test_exact

theorem wire_law : WireLaw := by
  exact DigitSight.panel17

end LiveDigit
