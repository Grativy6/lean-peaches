import Delivered
noncomputable section
namespace Upstream
open ClockAlgebra ClockRank Crossings ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents TileChoice AllFour Survival FourByThree OneFaded SpareWall ReservePrice ThreeBudgets BadValue Delivered
set_option maxHeartbeats 7000000
set_option maxRecDepth 8500

abbrev Word := List (Option Int) × List (Option Int)
def MayPrint (n r : Nat) (x y : List K) (p q d : Q) (s : Word) :=
  ∃ i j : Nat, i+j≤r ∧ ReadAt (Print n p d) x s.1 i ∧ ReadAt (Print n q d) y s.2 j

def Reliable {U : Type} (f : Word → U) (n a b : Nat) (x y : List K) :=
  ∀ p q d, Allowed p q d → ∀ s t,
    MayPrint n a x y originX originY base s →
    MayPrint n b x y p q d t → f s = f t → Hyper p q d

theorem joint_law (n a b : Nat) (x y : List K) (p q d : Q) :
    SamePacket n a b x y p q d ↔
    ∃ s, MayPrint n a x y originX originY base s ∧ MayPrint n b x y p q d s := by
  constructor
  · rintro ⟨i,j,k,l,h,g,⟨u,r,t⟩,⟨v,m,w⟩⟩
    exact ⟨(u,v),⟨i,k,h,r,m⟩,⟨j,l,g,t,w⟩⟩
  · rintro ⟨s,⟨i,k,h,r,m⟩,⟨j,l,g,t,w⟩⟩
    exact ⟨i,j,k,l,h,g,⟨s.1,r,t⟩,⟨s.2,m,w⟩⟩

variable {U : Type} {f : Word → U} {n a b : Nat} {x y : List K}

theorem source_law (h : Reliable f n a b x y) : Protected n a b x y := by
  intro p q d ok shared
  obtain ⟨s,g,v⟩ := (joint_law _ _ _ _ _ _ _ _).mp shared
  exact h _ _ _ ok s s g v rfl

theorem reversible_law (inj : Function.Injective f) :
    Reliable f n a b x y ↔ Protected n a b x y := by
  refine ⟨source_law,?_⟩
  intro h p q d ok s t v w e
  rw [←inj e] at w
  exact h p q d ok ((joint_law _ _ _ _ _ _ _ _).mpr ⟨s,v,w⟩)

theorem one_source_law (live : LegalMenu x y) (nd : y.Nodup) (encode : Word → U) :
    ¬ Reliable encode n 1 1 x y :=
  fun g => one_each_law n x y live nd (source_law g)

theorem full_cost_law (n t : Nat) (inj : Function.Injective f) :
    (∃ x y : List K, LegalMenu x y ∧ Reliable f n 1 1 x y ∧ x.length+y.length≤t) ↔
      8≤n ∧ (if n≤11 then 17 else 13) ≤ t := by
  simp only [reversible_law inj]
  exact hidden_law n t
end Upstream
