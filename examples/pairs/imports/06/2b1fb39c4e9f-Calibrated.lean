import IntegerPanel
import Remeasure

namespace LastSign
namespace Frame
variable {p : ℕ} (X : Frame p)

def valid (r d a b : ℕ) :=
  ∀ (c : ℕ → ℕ) y,
    (X.raw r d c (mag p d (c r)) y ↔ (p:X.R)^a ∣ y) ∧
    (X.raw r d c ((p:X.R)^d) y ↔ (p:X.R)^a ∣ y) ∧
    (X.raw r d c (-((p:X.R)^d)) y ↔ (p:X.R)^b ∣ y)

-- A first slot or an internal slot also has the prescribed exact power.
theorem calibrated (hu : X.twoUnit) {r d : ℕ} (h : r≤d+1) :
    X.valid r d r (min r d) := by
  intro c y
  let v := X.padded r d c
  have eq := X.slopes h c
  have last : (mag p d (c r):X.R) = X.values r d v r := congrFun eq r
  unfold raw
  rw [eq,last]
  exact ⟨X.previous r d v y,X.plus r d v y,X.minus hu r d v y⟩

theorem strict {d : ℕ} (hu : X.twoUnit) (c : ℕ → ℕ) :
    ¬ X.raw (d+1) d c ((p:X.R)^d) ((p:X.R)^d) ∧
      X.raw (d+1) d c (-((p:X.R)^d)) ((p:X.R)^d) := by
  obtain ⟨_,a,b⟩ := X.calibrated hu (le_refl (d+1)) c ((p:X.R)^d)
  rw [min_eq_right (by omega : d≤d+1)] at b
  exact ⟨mt a.mp (X.distinct d),b.mpr (dvd_refl _)⟩
end Frame

namespace Table
-- Fill an unknown full reading into the seven given readings.
def fill (n : ℕ) (a b c : Bool) := if a && b && c then n else scalar a b c
def check (n : ℕ) (a b c x y z : Bool) :=
  let U := fill n (a||x) (b||y) (c||z)
  let I := fill n (a&&x) (b&&y) (c&&z)
  let L := fill n a b c
  let R := fill n x y z
  L+R ≤ U+I ∧ U+I+scalar a b c+scalar x y z ≤
    L+R+scalar (a||x) (b||y) (c||z)+scalar (a&&x) (b&&y) (c&&z)

def admissible (n : ℕ) := ∀ a b c x y z, check n a b c x y z

theorem window (n : ℕ) : admissible n ↔ n=18 ∨ n=19 := by
  constructor
  · intro h
    have a := h true true false false true true
    change 17+1≤n+0 ∧ n+0+17+1≤17+1+19+0 at a
    omega
  · rintro (rfl|rfl) <;> unfold admissible check fill scalar bit <;> decide +kernel

theorem envelope (a b : ℕ) (ha : admissible a) (hb : admissible b) :
    |(a:ℝ)-(b:ℝ)| ≤ 1 := by
  have la := (window a).mp ha
  have lb := (window b).mp hb
  exact Peaches.Contact.diameter (left:=17) (right:=1) (base:=0)
    (by rcases la with rfl|rfl <;> norm_num) (by rcases la with rfl|rfl <;> norm_num)
    (by rcases lb with rfl|rfl <;> norm_num) (by rcases lb with rfl|rfl <;> norm_num)

theorem profiles (X : Frame 17) (hu : X.twoUnit) (x y : Bool) :
    X.valid 0 1 0 0 ∧ X.valid (bit x) 1 (bit x) (bit x) ∧
    X.valid (bit x + bit y) 1 (exp x y false) (exp x y true) := by
  refine ⟨X.calibrated hu (by decide),?_,?_⟩
  · have h : bit x ≤ 1 := by cases x <;> decide
    simpa [min_eq_left h] using X.calibrated hu (show bit x ≤ 1+1 by omega)
  · exact X.calibrated hu (by cases x <;> cases y <;> decide)
end Table
end LastSign
