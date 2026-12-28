import Routing
namespace Parcel
open RunNames LineItems

-- Plate, frame, finish, plate, frame. These are line references, never additional charges.
def strip : List Nat := [0,1,2,0,1]
def sixMarks := 6
def threeMarks := route 5 2 3
def agreesStrip (tag : Nat → Nat) :=
  ∀ i j, i≤5 → j≤5 → tag i=tag j →
    (success welded plate strip i ↔ success welded plate strip j) ∧
    (success plate welded strip i ↔ success plate welded strip j)

def WeldLaw : Prop :=
allN (fun i => iffP (success welded plate strip i) (eqN i two))

def PlateLaw : Prop :=
allN (fun i => iffP (success plate welded strip i) (eqN i three))

def StripLaw : Prop :=
allMap (fun tag => iffP (agreesStrip tag) (paired welded plate five tag))

def DelayLaw : Prop :=
both (both (Fits sixMarks three threeMarks) (agreesStrip threeMarks))
  (deny (someMap (fun tag => both (Fits sixMarks two tag) (agreesStrip tag))))

theorem first_pair (xs : List Nat) (x : 0∈xs) (y : 1∈xs) : welded xs := by
  intro i hi
  by_cases e : i=2
  · subst i; exact ⟨1,y,by decide,rfl⟩
  · exact ⟨0,x,by decide,show decide (0<3 ∧ 0+i≠2)=true from decide_eq_true (by omega)⟩

theorem all_three (xs : List Nat) (x : 0∈xs) (y : 1∈xs) (z : 2∈xs) : plate xs := by
  intro i h
  have e : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases e with rfl|rfl|rfl
  · exact ⟨0,x,by decide,rfl⟩
  · exact ⟨1,y,by decide,rfl⟩
  · exact ⟨2,z,by decide,rfl⟩

theorem weld_law : WeldLaw := by
  intro i
  constructor
  · intro ok
    have h : 2≤i ∧ i+3≤5 := space_law _ _ _ _ _ workshop_law.2.1 workshop_law.1 _ _ ok
    change i=2
    omega
  · intro e
    change i=2 at e
    subst i
    exact ⟨first_pair _ (by decide) (by decide),all_three _ (by decide) (by decide) (by decide)⟩

theorem plate_law : PlateLaw := by
  intro i
  constructor
  · intro ok
    have h : 3≤i ∧ i+2≤5 := space_law _ _ _ _ _ workshop_law.1 workshop_law.2.1 _ _ ok
    change i=3
    omega
  · intro e
    change i=3 at e
    subst i
    exact ⟨all_three _ (by decide) (by decide) (by decide),first_pair _ (by decide) (by decide)⟩

theorem strip_law : StripLaw := by
  intro tag
  constructor
  · intro h
    apply (route_law _ _ _ _ _ workshop_law.2.1 workshop_law.1 5 tag).mpr
    constructor
    · intro i j live le eq
      change 2≤i ∧ i+3≤5 at live
      have e : i=2 := by omega
      have y : j=2 := (weld_law j).mp ((h i j (by omega) le eq).1.mp ((weld_law i).mpr e))
      exact e.trans y.symm
    · intro i j live le eq
      change 3≤i ∧ i+2≤5 at live
      have e : i=3 := by omega
      have y : j=3 := (plate_law j).mp ((h i j (by omega) le eq).2.mp ((plate_law i).mpr e))
      exact e.trans y.symm
  · rintro ⟨⟨a,l⟩,⟨b,r⟩⟩ i j x y eq
    exact ⟨(l strip rfl _ x).symm.trans (by rw [eq];exact l strip rfl _ y),
      (r strip rfl _ x).symm.trans (by rw [eq];exact r strip rfl _ y)⟩

theorem delay_law : DelayLaw := by
  refine ⟨⟨bounded 5 2 3 (Nat.le_succ 2),(strip_law _).mpr (either_law _ _ _ _ _ workshop_law.2.1 workshop_law.1 (Nat.le_succ 2) 5)⟩,?_⟩
  rintro ⟨tag,cap,ok⟩
  exact blind_law.2.2.1 ⟨tag,cap,(strip_law _).mp ok⟩
end Parcel
