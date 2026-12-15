import CleanPeaches.Translation.Permits
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.Tactic

/-! Signed speed at one instant. Angles are measured in turns.
The observation model constrains profiles, not solutions of a PDE. -/
noncomputable section
namespace RingLab.Probe
open CleanPeaches.Layer

abbrev Circle := UnitAddCircle

/-- Applying this to both orders of a pair bounds the absolute difference. -/
def Regular (L : ℝ) (v : Circle → ℝ) :=
  ∀ x y, v x ≤ v y + L * dist x y

def Around (v : Circle → ℝ) := ∀ x, 0 < v x

variable {I : Type*} {L U : ℝ} {p : I → Circle} {e : I → ℝ}

/-- One possible profile, the actual readings and a check of their error bars. -/
structure World (p : I → Circle) (e : I → ℝ) (L : ℝ) where
  field : Circle → ℝ
  slope : Regular L field
  read : I → ℝ
  fits : ∀ i, |read i - field (p i)| ≤ e i

def Supports (x : World p e L) :=
  Permits World.read (fun _ ↦ ()) (fun y ↦ Around y.field) x

def cone (L : ℝ) (z x : Circle) := L * dist x z

theorem notch {v : Circle → ℝ} (h : Regular L v) (pos : 0 ≤ L) (z : Circle) :
    Regular L (fun x ↦ min (v x) (cone L z x)) := by
  intro x y
  dsimp only
  rw [←min_add_add_right]
  apply le_min
  · exact (min_le_left _ _).trans (h x y)
  apply (min_le_right _ _).trans
  unfold cone
  have bound := mul_le_mul_of_nonneg_left (dist_triangle x y z) pos
  linarith

/-- Necessary as well as sufficient, for *each* consistent transcript.
If a point z is missed, clip the actual profile against a cone at z. -/
theorem support_iff (pos : 0 ≤ L) (x : World p e L) :
    Supports x ↔ ∀ z, ∃ i, L * dist (p i) z < x.read i - e i := by
  constructor
  · intro claim z
    by_contra! miss
    let v := fun t ↦ min (x.field t) (cone L z t)
    have fits : ∀ i, |x.read i - v (p i)| ≤ e i := by
      intro i
      obtain ⟨lo,hi⟩ := abs_le.mp (x.fits i)
      unfold v cone
      rw [abs_le]
      exact ⟨by linarith [min_le_left (x.field (p i)) (L*dist (p i) z)],
        sub_le_comm.mp (le_min (by linarith) (miss i))⟩
    let y : World p e L := ⟨v,notch x.slope pos z,x.read,fits⟩
    have good : 0 < v z := claim y rfl rfl z
    exact good.not_ge ((min_le_right _ _).trans (by simp [cone]))
  intro yes y same _ z
  obtain ⟨i,hi⟩ := yes z
  have eq := congrFun same i
  have upper := (abs_le.mp (y.fits i)).2
  linarith [y.slope (p i) z]

/-- If the actual speed has margin U everywhere, must all possible
records certify a positive signed speed at every angle? -/
def Reliable (U L : ℝ) (p : I → Circle) (e : I → ℝ) :=
  ∀ x : World p e L, (∀ z, U ≤ x.field z) → Supports x

def lowReport (U : ℝ) (p : I → Circle) (L : ℝ) (pos : 0 ≤ L) (e : I → ℝ)
    (tolerance : ∀ i, 0 ≤ e i) : World p e L where
  field := fun _ ↦ U
  slope := fun x y ↦ le_add_of_nonneg_right (mul_nonneg pos dist_nonneg)
  read := fun i ↦ U - e i
  fits := by intro i;simp [abs_of_nonneg (tolerance i)]

theorem reliable_iff (pos : 0 ≤ L) (tol : ∀ i, 0 ≤ e i) :
    Reliable U L p e ↔ ∀ z, ∃ i, L * dist (p i) z < U - 2 * e i := by
  constructor
  · intro guarantee z
    have support := guarantee (lowReport U p L pos e tol) (fun _ ↦ le_rfl)
    obtain ⟨i,h⟩ := (support_iff pos _).mp support z
    change L * dist (p i) z < U - e i - e i at h
    exact ⟨i,by linarith⟩
  intro cover x h
  apply (support_iff pos x).mpr
  intro z
  obtain ⟨i,hi⟩ := cover z
  exact ⟨i,by linarith [(abs_le.mp (x.fits i)).1,h (p i)]⟩

/-- The same low transcript works for every tested point, including
points chosen in response to prior answers. -/
theorem shared {z : Circle} (pos : 0 ≤ L) (tol : ∀ i, 0 ≤ e i)
    (miss : ∀ i, U - 2 * e i ≤ L * dist (p i) z) :
    ∃ y : World p e L, y.read=(fun i ↦ U-e i) ∧ y.field z ≤ 0 := by
  let x := lowReport U p L pos e tol
  let v := fun t ↦ min U (cone L z t)
  have fits : ∀ i, |U-e i-v (p i)| ≤ e i := by
    intro i
    simp only [v,cone,abs_le]
    have low := miss i
    have nonneg := tol i
    rcases le_total U (L*dist (p i) z) with h|h
    · rw [min_eq_left h];constructor <;> linarith
    rw [min_eq_right h];constructor <;> linarith
  exact ⟨⟨v,notch x.slope pos z,fun i ↦ U-e i,fits⟩,rfl,by simp [v,cone]⟩

#print axioms support_iff
#print axioms reliable_iff
#print axioms shared
end RingLab.Probe
