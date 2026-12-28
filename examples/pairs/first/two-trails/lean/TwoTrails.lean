import Finding

namespace TwoTrails
open Source17 TwoReadings
def allG (p : Source17.Graph → Prop) := ∀ g,p g
def allL (p : List Nat → Prop) := ∀ xs,p xs
def allN (p : Nat → Prop) := ∀ i,p i
def allB (p : Bool → Prop) := ∀ i,p i
def allR (p : Result → Prop) := ∀ r,p r
def allC (p : Trace17.Card → Prop) := ∀ c,p c
def allT (p : Search17.Reader → Prop) := ∀ t,p t
def someN (p : Nat → Prop) := ∃ i,p i
def iffP (p q : Prop) := p ↔ q
def given (p q : Prop) := p → q
def both (p q : Prop) := p ∧ q
def either (p q : Prop) := p ∨ q
def deny (p : Prop) := ¬p
def leN (i j : Nat) := i≤j
def addN (i j : Nat) := i+j
def eqB (a b : Bool) := a=b
def eqR (a b : Result) := a=b
def member (i : Nat) (xs : List Nat) := i∈xs
def length (xs : List Nat) := xs.length
def link (x : Nat) (l : List Nat) := x::l
def empty : List Nat := []
def basis := Trace17.vs
def yesR := Result.yes
def noR := Result.no
def openR := Result.unresolved
def agree := true
def splitB := false
def file := Trace17.graph
def flag := Trace17.answer
def outcome := Trace17.out
def test := Trace17.Card.fresh
def splitCase := Trace17.Card.dissent
def ledger := Trace17.Card.copy
def lost := Trace17.Card.missing
def traceAt (c : Trace17.Card) (x : Nat) (l : List Nat) (ok : Bool) :=
  Trace17.rowAt c x = ⟨l,ok⟩
def sharedGap := Trace17.sharedGap
def fork := Trace17.fork
def cycle := Trace17.cycle
def finiteAt := Source17.covers
def viewed := Source17.seen
def finish := Source17.done
def reachable := Source17.reaches
def resolved := Source17.closed
def secondAt := Source17.solve
def holds := Source17.tells
def fixedBy := Source17.forces
def joined := Source17.supplied
def allRead := Source17.full
def roster := Source17.roster
def underBudget := Source17.budget
def price := Source17.least
def closeBy := Source17.short
def base := Search17.base
def change := Search17.diverted
def leaves := Search17.leaves
def solves := Search17.solves
def queries (g : Graph) (t : Search17.Reader) := (Search17.trace g t).length
def scan := Search17.scan

def VisitLaw : Prop :=
  allG (fun g => allN (fun a => allL (fun vs => given (finiteAt g a vs)
    (allN (fun y => iffP (member y (viewed g (addN (length vs) 1) a)) (reachable g a y))))))

def ClosureLaw : Prop :=
  allG (fun g => allN (fun a => allL (fun vs => given (finiteAt g a vs)
    (iffP (eqB (finish g (addN (length vs) 1) a) agree) (resolved g a)))))

def SoundLaw : Prop :=
  allG (fun g => allN (fun a => allN (fun b => allL (fun vs =>
    given (finiteAt g a vs) (given (finiteAt g b vs) (allB (fun m => allR (fun r =>
    iffP (eqR (secondAt g m a b vs) r) (holds g m a b r)))))))))

def ReportsLaw : Prop :=
  allC (fun c => holds (file c) (flag c) 3 4 (outcome c))

def ValuesLaw : Prop :=
  both (eqR (outcome test) yesR) (both (eqR (outcome splitCase) noR)
    (both (eqR (outcome ledger) noR) (eqR (outcome lost) openR)))

def TrailsLaw : Prop :=
  both (allC (fun c => traceAt c 3 (link 3 (link 1 empty)) agree))
    (both (traceAt test 4 (link 4 (link 2 empty)) agree)
    (both (traceAt splitCase 4 (link 4 (link 2 empty)) agree)
    (both (traceAt ledger 4 (link 4 (link 5 (link 3 (link 1 empty)))) agree)
          (traceAt lost 4 (link 4 (link 6 empty)) splitB))))

def ForkLaw : Prop :=
  both (eqR (secondAt sharedGap agree 3 4 basis) noR)
    (both (eqR (secondAt fork agree 3 4 basis) yesR)
          (eqR (secondAt cycle agree 3 4 basis) openR))

def WithdrawLaw : Prop :=
  allG (fun g => allB (fun m => allN (fun a => allN (fun b => allL (fun us =>
    iffP (fixedBy g m a b us noR) (either (eqB m splitB) (joined g a b us)))))))

def ConfirmLaw : Prop :=
  allG (fun g => allB (fun m => allN (fun a => allN (fun b => allL (fun us =>
    iffP (fixedBy g m a b us yesR) (both (holds g m a b yesR) (allRead g a b us)))))))

def OpenLaw : Prop :=
  allG (fun g => allB (fun m => allN (fun a => allN (fun b => allL (fun us =>
    iffP (fixedBy g m a b us openR) (both (holds g m a b openR) (allRead g a b us)))))))

def DistanceLaw : Prop :=
  allG (fun g => allB (fun m => allN (fun a => allN (fun b => allN (fun k =>
    iffP (underBudget g m a b noR k) (either (eqB m splitB) (closeBy g a b k)))))))

def AllLaw : Prop :=
  allG (fun g => allB (fun m => allN (fun a => allN (fun b => allR (fun r =>
    allL (fun vs => given (holds g m a b r) (given (deny (eqR r noR))
       (given (roster g a b vs) (price g m a b r (length vs))))))))))

def DisagreeLaw : Prop :=
  allG (fun g => allN (fun a => allN (fun b => price g splitB a b noR 0)))

def FreshLaw : Prop :=
  price (file test) agree 3 4 yesR 4

def CopyLaw : Prop :=
  price (file ledger) agree 3 4 noR 2

def MissingLaw : Prop :=
  price (file lost) agree 3 4 openR 4

def ReceiptLaw : Prop :=
  fixedBy (file ledger) agree 3 4 (link 4 (link 5 empty)) noR

def CleanLaw : Prop :=
  allN (fun n => holds (base n) agree 0 1 yesR)

def DiversionLaw : Prop :=
  allN (fun n => allN (fun i => given (member i (leaves n))
    (price (change n i) agree 0 1 noR 2)))

def SearchLaw : Prop :=
  allN (fun n => allT (fun t => given (solves n t)
    (someN (fun i => both (member i (leaves n)) (leN (addN n 1) (queries (change n i) t))))))

def ScanLaw : Prop :=
  allN (fun n => both (solves n (scan (leaves n)))
    (allG (fun g => leN (queries g (scan (leaves n))) (addN n 1))))

theorem visit_law : VisitLaw := by
  exact fun _ _ _ h _ => Source17.reaches_all h

theorem closure_law : ClosureLaw := by
  exact fun _ _ _ h => Source17.closes_all h

theorem sound_law : SoundLaw := by
  exact fun _ _ _ _ x y => Source17.correct x y

theorem reports_law : ReportsLaw := by
  exact Trace17.record

theorem values_law : ValuesLaw := by
  have h := Trace17.answers
  simp only [List.cons.injEq] at h
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

theorem trails_law : TrailsLaw := by
  exact ⟨fun c => by cases c <;> rfl,rfl,rfl,rfl,rfl⟩

theorem fork_law : ForkLaw := by
  exact Trace17.controls

theorem withdraw_law : WithdrawLaw := by
  exact fun _ _ _ _ _ => Source17.no

theorem confirm_law : ConfirmLaw := by
  exact fun _ _ _ _ _ => Source17.yes

theorem open_law : OpenLaw := by
  exact fun _ _ _ _ _ => Source17.undecided

theorem distance_law : DistanceLaw := by
  exact fun _ _ _ _ _ => Source17.cheap

theorem all_law : AllLaw := by
  exact fun _ _ _ _ _ _ p h list => Source17.full_price p h list

theorem disagree_law : DisagreeLaw := by
  exact Source17.split_answers

theorem fresh_law : FreshLaw := by
  exact Trace17.fresh_cost

theorem copy_law : CopyLaw := by
  exact Trace17.copy_cost

theorem missing_law : MissingLaw := by
  exact Trace17.missing_cost

theorem receipt_law : ReceiptLaw := by
  exact Trace17.receipt

theorem clean_law : CleanLaw := by
  exact Search17.fresh

theorem diversion_law : DiversionLaw := by
  exact Search17.two

theorem search_law : SearchLaw := by
  exact Search17.lower

theorem scan_law : ScanLaw := by
  exact Search17.upper

theorem prior : TwoEndorsements.TrialLaw := by
  exact TwoEndorsements.trial_law

end TwoTrails
