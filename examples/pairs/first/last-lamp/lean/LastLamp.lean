import Examples
import EarlyPrice

namespace LastLamp

abbrev Plan := Lamps.Plan
def allN (f : Nat → Prop) := ∀ i, f i
def allPlans (f : Plan → Prop) := ∀ p, f p
def both (p q : Prop) := p ∧ q
def either (p q : Prop) := p ∨ q
def deny (p : Prop) := ¬p
def given (p q : Prop) := p → q
def iffP (p q : Prop) := p ↔ q
def eqN (a b : Nat) := a=b
def leN (a b : Nat) := a≤b
def ltN (a b : Nat) := a<b
def plus (a b : Nat) := a+b
def sub (a b : Nat) := a-b
def half (a : Nat) := a/2
def scale (a : Nat) := 2^a
def select := Nat.choose
def total := Lamps.run
def zeroCase (m a b : Nat) := if m=0 then a else b
def fixed := BeforeOne.Desk.Fixed
def adaptive := BeforeOne.Desk.AdaptiveAt
def matchesAll := Lamps.correct
def separates := Lamps.safe
def same (p : Plan) (i j : Nat) := p.first i=p.first j
def strategy := Lamps.valid
def menu := Lamps.allows
def seats := Lamps.seats
def makePlan := Lamps.survey
def single := Lamps.wire
def visible := Lamps.Four.room
def joint := Lamps.Four.together

def bottom : Nat → Nat → Nat :=
  fun d q => half (sub (plus d 1) q)

def middle : Nat → Nat → Nat :=
  fun d q => total (plus q 1) (fun i => select d (plus (bottom d q) i))

def peak : Nat → Nat :=
  fun m => zeroCase m 0 (select m (half m))

def FixedLaw : Prop :=
  allN (fun n => allN (fun m => iffP (fixed n m) (leN n (peak m))))

def AdaptiveLaw : Prop :=
  allN (fun n => allN (fun d => iffP (adaptive n d) (leN n (scale d))))

def LinkLaw : Prop :=
  allN (fun n => allN (fun d => iffP (menu n d 1) (fixed n (plus d 1))))

def ReceiptLaw : Prop :=
  allN (fun n => allPlans (fun p => iffP (matchesAll n p) (separates n p)))

def IdentityLaw : Prop :=
  allN (fun n => allPlans (fun p => given (matchesAll n p)
    (allN (fun i => allN (fun j => given (ltN i n) (given (ltN j n)
      (given (same p i j) (eqN i j))))))))

def MenuLaw : Prop :=
  allN (fun n => allN (fun d => allN (fun q => given (ltN 0 q)
    (iffP (menu n d q) (leN n (seats d q))))))

def RuleLaw : Prop :=
  allN (fun d => allN (fun q => eqN (seats d q) (middle d q)))

def ConstructionLaw : Prop :=
  allN (fun n => allN (fun d => allN (fun q => given (ltN 0 q)
    (given (leN n (seats d q)) (strategy n d q (makePlan d q))))))

def FullLaw : Prop :=
  allN (fun d => allN (fun q => given (ltN 0 q)
    (iffP (menu (scale d) d q) (leN d q))))

def WireLaw : Prop :=
  allN (fun n => allN (fun k => iffP (single n k) (menu n (plus k 1) 1)))

def FourLaw : Prop :=
  allN (fun n => iffP (visible n 2) (leN n 41))

def FiveLaw : Prop :=
  allN (fun n => iffP (visible n 1) (leN n 42))

def TogetherLaw : Prop :=
  allN (fun n => iffP (joint n 1 2) (leN n 41))

def FrontierLaw : Prop :=
  allN (fun h => allN (fun q => iffP (joint 42 h q)
    (either (both (eqN h 0) (leN 2 q)) (both (eqN h 1) (leN 3 q)))))

def OriginalLaw : Prop :=
  both (both (both (fixed 17 6) (deny (fixed 17 5)))
      (both (adaptive 17 5) (deny (adaptive 17 4))))
    (both (both (fixed 42 8) (deny (fixed 42 7)))
      (both (adaptive 42 6) (deny (adaptive 42 5))))

def PricesLaw : Prop :=
  both (eqN (seats 6 1) 35) (both (eqN (seats 6 2) 50)
    (both (eqN (seats 6 3) 56) (both (eqN (seats 6 4) 62)
      (both (eqN (seats 6 5) 63) (eqN (seats 6 6) 64)))))

theorem fixed_law : FixedLaw := by
  exact BeforeOne.Desk.fixed_iff

theorem adaptive_law : AdaptiveLaw := by
  exact BeforeOne.Adaptive.capacity

theorem link_law : LinkLaw := by
  exact Lamps.fixed_equiv

theorem receipt_law : ReceiptLaw := by
  exact fun _ _ => ⟨Lamps.necessary,Lamps.sufficient⟩

theorem identity_law : IdentityLaw := by
  exact fun _ _ C _ _ I J => Lamps.injective (Lamps.necessary C) I J

theorem menu_law : MenuLaw := by
  exact Lamps.capacity

theorem rule_law : RuleLaw := by
  exact Lamps.rule

theorem construction_law : ConstructionLaw := by
  exact fun _ _ _ P H => Lamps.build P H

theorem full_law : FullLaw := by
  exact Lamps.full_iff

theorem wire_law : WireLaw := by
  exact Lamps.nothing_saved

theorem four_law : FourLaw := by
  exact Lamps.Four.exact4

theorem five_law : FiveLaw := by
  exact Lamps.Four.exact5

theorem together_law : TogetherLaw := by
  exact Lamps.Four.joint

theorem frontier_law : FrontierLaw := by
  exact Lamps.Four.frontier

theorem original_law : OriginalLaw := by
  exact ⟨BeforeOne.Desk.seventeen,BeforeOne.Desk.forty_two⟩

theorem prices_law : PricesLaw := by
  simp only [PricesLaw,seats,both,eqN,Lamps.rule]
  decide +kernel

end LastLamp
