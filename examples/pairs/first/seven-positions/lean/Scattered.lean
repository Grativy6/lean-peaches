import Room105
namespace Scattered
open Window.Address
abbrev Panel := Twenty.Panel
abbrev Agenda := Twenty.Adaptive.Agenda
def allN (f : Nat → Prop) := ∀ i,f i
def allPanels (f : Panel → Prop) := ∀ l,f l
def given (p q : Prop) := p → q
def both (p q : Prop) := p ∧ q
def either (p q : Prop) := p ∨ q
def iffP (p q : Prop) := p ↔ q
def eqN (i j : Nat) := i=j
def leN (i j : Nat) := i≤j
def before (i j x y : Nat) := if i<j then x else y
def plus (i j : Nat) := i+j
def sub (i j : Nat) := i-j
def top (i j : Nat) := max i j
def modN (i j : Nat) := i%j
def scale (i : Nat) := 2^i
def number (l : Panel) := l.length
def costA (a : Agenda) := a.length
def subset (p q : Panel) := p ⊆ q
def first := Twenty.first
def middle := Twenty.middle
def five := Twenty.five
def qfive := Twenty.Adaptive.q5
def qsix := Twenty.Adaptive.q6
def finalStep := Twenty.Adaptive.wait
def reads := Twenty.good
def within := Twenty.within
def paid := Twenty.pass
def possible := Twenty.sufficient
def room := Twenty.room
def feedback := Twenty.Adaptive.feedback
def can (d N : Nat) (t : Agenda) := Twenty.Adaptive.directs d N (Twenty.Adaptive.steps t)
def padding := Twenty.padded
def decides := Decides 10 27
def lasts := Twenty.lasts
def roster (i : Nat) := i∈Twenty.addresses
def early (i : Nat) := i∈Twenty.initial
def sizes := Twenty.addresses.Nodup ∧ Twenty.addresses.length=20 ∧
  Twenty.initial.Nodup ∧ Twenty.initial.length=24
def deny (p : Prop) := ¬p

def ceiling : Nat → Nat → Nat :=
  fun d L => before L 7 0 (top (plus L 1) (sub d 1))

def target : Nat → Nat :=
  fun d => top 8 (sub d 1)

def price : Nat → Nat :=
  fun d => before d 7 7 (before d 17 6 5)

def permitted : Nat → Nat → Nat → Prop :=
  fun d W b => both (leN 7 W) (either (leN 7 b)
    (either (both (leN 7 d) (leN 6 b)) (both (leN 17 d) (both (leN 15 W) (leN 5 b)))))

def StairLaw : Prop :=
  allN (fun d => given (leN 6 d) (allN (fun L => allN (fun B => allN (fun N =>
    iffP (decides d L B N) (leN B (ceiling d L)))))))

def OutcomeLaw : Prop :=
  allN (fun d => allN (fun x => allN (fun y => given (leN 6 d)
    (given (paid d x) (given (paid d y) (iffP (eqN (modN x 256) (modN y 256))
      (eqN (modN x (scale (target d))) (modN y (scale (target d))))))))))

def FirstLaw : Prop :=
  allN (fun N => allN (fun a => iffP (lasts 6 N a) (early a)))

def LaterLaw : Prop :=
  allN (fun d => allN (fun N => allN (fun a => given (leN 7 d)
    (iffP (lasts d N a) (roster a)))))

def CountsLaw : Prop :=
  sizes

def PaddedLaw : Prop :=
  allN (fun d => allN (fun N => allN (fun W => allN (fun n =>
    given (leN 6 d) (given (leN (plus 3 d) W) (given (paid d n) (padding d N W n)))))))

def FixedLaw : Prop :=
  allN (fun d => allN (fun N => allN (fun b => given (leN 6 d)
    (iffP (possible d N b) (leN (price d) b)))))

def ReachLaw : Prop :=
  allN (fun d => allN (fun N => allN (fun W => allN (fun b => given (leN 6 d)
    (iffP (room d N W b) (permitted d W b))))))

def SevenLaw : Prop :=
  allN (fun d => allN (fun N => given (leN 6 d) (reads d N first)))

def SixLaw : Prop :=
  allN (fun d => allN (fun N => given (leN 7 d) (reads d N middle)))

def FiveLaw : Prop :=
  allN (fun d => allN (fun N => given (leN 17 d) (reads d N five)))

def RequiredLaw : Prop :=
  allN (fun N => allPanels (fun l => iffP (reads 6 N l) (subset first l)))

def NearbyLaw : Prop :=
  allN (fun d => allN (fun N => allPanels (fun l => given (leN 7 d)
    (given (within l 7) (given (leN (number l) 6) (iffP (reads d N l) (subset middle l)))))))

def ClosestLaw : Prop :=
  allN (fun d => allN (fun N => allPanels (fun l => given (leN 17 d)
    (given (within l 15) (given (leN (number l) 5) (iffP (reads d N l) (subset five l)))))))

def AdaptiveLaw : Prop :=
  allN (fun d => allN (fun N => allN (fun b => given (leN 6 d)
    (iffP (feedback d N b) (leN 5 b)))))

def DirectedLaw : Prop :=
  both (eqN (costA qfive) 5)
    (allN (fun d => allN (fun N => given (leN 6 d) (can d N qfive))))

def ReplyLaw : Prop :=
  both (eqN (costA finalStep) 5)
    (allN (fun d => allN (fun N => given (leN 7 d) (can d N finalStep))))

def SplitLaw : Prop :=
  both (eqN (costA qsix) 6)
    (allN (fun d => allN (fun N => given (leN 6 d) (can d N qsix))))

def FortyLaw : Prop :=
  allN (fun N => both (reads 40 N five) (both (eqN (target 40) 39)
    (both (deny (decides 40 6 1 N)) (decides 40 7 39 N))))

theorem stair_law : StairLaw := by
  exact fun _ H => Window.Address.stairs20 H

theorem outcome_law : OutcomeLaw := by
  exact Twenty.outcome

theorem first_law : FirstLaw := by
  exact Twenty.exactly6

theorem later_law : LaterLaw := by
  exact Twenty.exactly

theorem counts_law : CountsLaw := by
  exact ⟨Twenty.roster.1,Twenty.roster.2,Twenty.roster6⟩

theorem padded_law : PaddedLaw := by
  exact Twenty.padding

theorem fixed_law : FixedLaw := by
  exact Twenty.exact_cost

theorem reach_law : ReachLaw := by
  exact Twenty.boundary

theorem seven_law : SevenLaw := by
  exact Twenty.all_seven

theorem six_law : SixLaw := by
  exact Twenty.all_six

theorem five_law : FiveLaw := by
  exact Twenty.all_five

theorem required_law : RequiredLaw := by
  exact Twenty.every_one

theorem nearby_law : NearbyLaw := by
  exact Twenty.nearest6

theorem closest_law : ClosestLaw := by
  exact Twenty.nearest5

theorem adaptive_law : AdaptiveLaw := by
  exact Twenty.Adaptive.optimum

theorem directed_law : DirectedLaw := by
  exact ⟨rfl,Twenty.Adaptive.directed⟩

theorem reply_law : ReplyLaw := by
  exact ⟨rfl,Twenty.Adaptive.one_reply⟩

theorem split_law : SplitLaw := by
  exact ⟨rfl,Twenty.Adaptive.two_round⟩

theorem forty_law : FortyLaw := by
  intro N
  exact ⟨Twenty.all_five 40 N (by decide),rfl,
    fun H => (by decide : ¬1≤cap20 40 6) ((Window.Address.stairs20 (by decide) _ _ _).mp H),
    (Window.Address.stairs20 (by decide : 6≤40) 7 39 N).mpr (by decide)⟩

end Scattered
