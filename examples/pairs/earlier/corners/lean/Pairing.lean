import Price
namespace Pairing
open Shape Peaches Peaches.Live

def square : Gate := fun _ _ => true
def diagonal : Gate := fun x e => x == e
def single : Gate := fun x e => x && e
def switch (x y e : Bool) := if e then y else x
/-- Whenever there is a fault, the effect points to a faulty job. -/
def hidden (x y e : Bool) := (x && y) = false → switch x y e = false
def profile (u e : Bool) := ∃ x y, hidden x y e ∧ (x && y) = u
def allWorkers := ∀ x y, ∃ e, hidden x y e
def one (q : Bool → Bool → Bool → Bool) :=
  ∀ x y e u v f, hidden x y e → hidden u v f → q x y e = q u v f →
    (x && y) = (u && v) ∧ e = f

theorem closed : zero (allows single) := by
  intro x e y f p q
  simp [allows,single] at p q
  simp [p,q]

theorem diag : wide diagonal ∧ ¬fork diagonal ∧ ¬zero (allows diagonal) := by
  have w : wide diagonal :=
    ⟨fun x => ⟨x,by simp [allows,diagonal]⟩,fun e => ⟨e,by simp [allows,diagonal]⟩⟩
  refine ⟨w,?_,fun z => Bool.noConfusion (z false false true true rfl rfl).1⟩
  rintro ⟨e,i,j⟩
  cases e <;> contradiction

instance (x y e : Bool) : Decidable (hidden x y e) := by unfold hidden; infer_instance

theorem pairs (u e : Bool) : profile u e := by
  exact ⟨u,u,by cases u <;> cases e <;> decide,by cases u <;> rfl⟩
theorem workers : allWorkers := by
  intro x y
  exact ⟨x,by cases x <;> cases y <;> decide⟩
theorem decode (x y e : Bool) (h : hidden x y e) : switch x y e = (x && y) := by
  cases x <;> cases y <;> cases e <;> first | rfl | exact h rfl

theorem one_fails (q : Bool → Bool → Bool → Bool) : ¬one q := by
  intro good
  have a : q false false false ≠ q false false true :=
    fun h => Bool.noConfusion (good false false false false false true (by decide) (by decide) h).2
  have b : q false false false ≠ q true true true :=
    fun h => Bool.noConfusion (good false false false true true true (by decide) (by decide) h).2
  have c : q false false true ≠ q true true true :=
    fun h => Bool.noConfusion (good false false true true true true (by decide) (by decide) h).1
  generalize q false false false = x at *
  generalize q false false true = y at *
  generalize q true true true = z at *
  cases x <;> cases y <;> cases z <;> contradiction

theorem free (k : Nat) : Before square 0 0 (empty 2) k ↔ 3 ≤ k := by
  have w : wide square := ⟨fun _ => ⟨false,rfl⟩,fun _ => ⟨false,rfl⟩⟩
  have l : Both 0 0 (empty 2) := live_iff.mpr (by decide)
  exact price w l ⟨false,rfl,rfl⟩
end Pairing
