import PrefixPrice
noncomputable section
namespace FourEndings
open Stripes.Deep
def allN (p : Nat → Prop) := ∀ i,p i
def someN (p : Nat → Prop) := ∃ i,p i
def given (p q : Prop) := p → q
def both (p q : Prop) := p ∧ q
def either (p q : Prop) := p ∨ q
def eqN (x y : Nat) := x=y
def addN (x y : Nat) := x+y
def mulN (x y : Nat) := x*y
def subN (x y : Nat) := x-y
def leN (x y : Nat) := x≤y
def words (t : Nat) := 4^t
def pays := Stripes.Deep.score
def agrees (b t i j : Nat) :=
  atWord b t (i+4^t*j)=atWord b t i
def tested (b t n : Nat) := work b t=n

def chosen : Nat → Prop :=
  fun b => either (eqN b 59) (eqN b 78)

def lost : Nat → Nat → Nat → Prop :=
  fun b t n => pays b t 1 0 n

def pending : Nat → Nat → Nat → Prop :=
  fun b t n => pays b t 0 1 n

def pair : Nat → Prop :=
  fun t => both (pending 59 t 0)
    (both (someN (fun u => both (lost 59 t u) (eqN (mulN 4 u) (mulN 3 (words t)))))
      (both (pending 78 t 4) (someN (fun v => both (lost 78 t v)
        (eqN (addN (mulN 12 v) 32) (mulN 11 (words t)))))))

def joint : Nat → Nat → Prop :=
  fun t z => someN (fun u => someN (fun v =>
    both (tested 59 t u) (both (tested 78 t v) (eqN (addN u v) z))))

def OriginalLaw : Prop :=
  allN (fun t => given (leN 2 t) (given (leN t 38) (
    pair t)))

def ExtendedLaw : Prop :=
  allN (fun t => given (leN 2 t) (given (leN t 41) (
    pair t)))

def OpeningLaw : Prop :=
  allN (fun b => allN (fun g => allN (fun w =>
    given (chosen b) (
    pays b 1 g w (addN (mulN 2 g) (mulN 2 w))))))

def SameLaw : Prop :=
  allN (fun b => allN (fun t => allN (fun i =>
    allN (fun j => given (chosen b) (given (leN t 41) (
    agrees b t i j))))))

def OddLaw : Prop :=
  allN (fun t => allN (fun g => allN (fun w =>
    given (leN 2 t) (
    someN (fun z => both (pays 59 t g w z) (eqN (mulN 4 z) (mulN 3 (mulN (words t) g))))))))

def EvenLaw : Prop :=
  allN (fun t => allN (fun g => allN (fun w =>
    given (leN 2 t) (given (leN t 41) (
    someN (fun z => both (pays 78 t g w z)
      (eqN (addN (mulN 12 z) (mulN 32 g)) (addN (mulN 11 (mulN (words t) g)) (mulN 48 w)))))))))

def UniqueLaw : Prop :=
  allN (fun b => allN (fun t => allN (fun g =>
    allN (fun w => allN (fun u => allN (fun v =>
    given (pays b t g w u) (given (pays b t g w v) (
    eqN u v))))))))

def TwoLaw : Prop :=
  allN (fun b => given (chosen b) (
    tested b 2 12))

def FinishedLaw : Prop :=
  allN (fun t => given (leN 2 t) (
    tested 59 t 12))

def MovingLaw : Prop :=
  allN (fun t => given (leN 2 t) (given (leN t 42) (
    tested 78 t (subN (mulN 16 t) 20))))

def BillLaw : Prop :=
  allN (fun t => given (leN 2 t) (given (leN t 42) (
    joint t (subN (mulN 16 t) 8))))

def UniqueWorkLaw : Prop :=
  allN (fun b => allN (fun t => allN (fun u =>
    allN (fun v => given (tested b t u) (given (tested b t v) (
    eqN u v))))))

def ConcreteLaw : Prop :=
  joint 41 648

theorem original_law : OriginalLaw := by
  intro t L H
  obtain ⟨x,y,z,w⟩ := at_ten L H
  refine ⟨?_,⟨_,?_,y⟩,?_,⟨_,?_,w⟩⟩
  · exact (waiting _ _ _ _ _ _).trans x
  · exact losses _ _ _ _ _ _
  · exact (waiting _ _ _ _ _ _).trans z
  · exact losses _ _ _ _ _ _

theorem extended_law : ExtendedLaw := by
  intro t L H
  obtain ⟨x,y,z,w⟩ := through_forty_one t L H
  refine ⟨?_,⟨_,?_,y⟩,?_,⟨_,?_,w⟩⟩
  · exact (waiting _ _ _ _ _ _).trans x
  · exact losses _ _ _ _ _ _
  · exact (waiting _ _ _ _ _ _).trans z
  · exact losses _ _ _ _ _ _

theorem opening_law : OpeningLaw := by
  exact first_cost

theorem same_law : SameLaw := by
  exact stable_ending

theorem odd_law : OddLaw := by
  intro t g w L
  exact ⟨_,rfl,untouched t g w L⟩

theorem even_law : EvenLaw := by
  intro t g w L H
  exact ⟨_,rfl,four_left t g w L H⟩

theorem unique_law : UniqueLaw := by
  intro b t g w u v x y
  exact Eq.trans (Eq.symm x) y

theorem two_law : TwoLaw := by
  exact Stripes.Deep.two

theorem finished_law : FinishedLaw := by
  exact stop_cost

theorem moving_law : MovingLaw := by
  intro t L H
  have e := regular_cost t L H
  unfold tested subN mulN
  omega

theorem bill_law : BillLaw := by
  intro t L H
  have e := bill t L H
  refine ⟨_,_,rfl,rfl,?_⟩
  unfold eqN addN subN mulN
  omega

theorem unique_work_law : UniqueWorkLaw := by
  intro b t u v X Y
  exact Eq.trans (Eq.symm X) Y

theorem concrete_law : ConcreteLaw := by
  exact bill_law 41 (by unfold leN;decide) (by unfold leN;decide)

end FourEndings
