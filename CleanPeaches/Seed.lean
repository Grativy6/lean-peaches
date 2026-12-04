module

public import CleanPeaches.Certificate
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Christopher Pang's signed-row example from the original #11880. Specialize the
two directions directly to the integer row and rational scales used by the reader. -/
@[expose] public section
namespace CleanPeaches.Seed

def Whole (q : ℚ) : Prop := ∃ z : ℤ, (z : ℚ) = q
def Both (u : ℚ) (x y : ℤ) : Prop := Whole (u*x) ∧ Whole (u*y)

theorem forward (x y : ℤ) (u : ℚ) (h : Both u x y) : Whole (u * (2*x-y : ℤ)) := by
  obtain ⟨⟨m,hm⟩,⟨n,hn⟩⟩ := h
  refine ⟨2*m-n, ?_⟩
  push_cast
  rw [hm,hn]
  ring

private theorem carry {c x : ℤ} (divides : c ∣ x) {u : ℚ} (passes : Whole (u*c)) :
    Whole (u*x) := by
  obtain ⟨k,rfl⟩ := divides
  obtain ⟨z,hz⟩ := passes
  exact ⟨z*k, by rw [Int.cast_mul,Int.cast_mul,hz,mul_assoc]⟩

def testDen (c x : ℤ) := if c=0 then 2*x else c

/-- A nondivisible piece has a concrete separating rational scale, even if the row cancels. -/
theorem separate {c x : ℤ} (bad : ¬c ∣ x) :
    testDen c x ≠ 0 ∧ Whole ((1/(testDen c x : ℚ))*c) ∧
      ¬ Whole ((1/(testDen c x : ℚ))*x) := by
  by_cases hc : c=0
  · subst c
    have hx : x ≠ 0 := by simpa using bad
    have hxq : (x : ℚ) ≠ 0 := by exact_mod_cast hx
    simp only [testDen, ite_true, Int.cast_zero, mul_zero]
    refine ⟨mul_ne_zero (by decide : (2:ℤ) ≠ 0) hx, ⟨0,by simp⟩, ?_⟩
    rintro ⟨n, hn⟩
    have half : (1 / ((2*x : ℤ) : ℚ))*x = 1/2 := by push_cast; field_simp
    have e : (((2*n : ℤ) : ℚ)) = 1 := by push_cast; rw [hn,half]; norm_num
    have : 2*n = 1 := by exact_mod_cast e
    omega
  · have hcq : (c : ℚ) ≠ 0 := by exact_mod_cast hc
    simp only [testDen, ite_eq_right hc]
    refine ⟨hc, ⟨1,by simp [hcq]⟩, ?_⟩
    rintro ⟨n,hn⟩
    apply bad
    refine ⟨n, ?_⟩
    have e : (x : ℚ) = c*n := by rw [hn]; field_simp
    exact_mod_cast e

def rowFields (x y c d : ℤ) (good : Bool) : Fields :=
  [("reading",.integer c),("returns",.answer good),
   ("test scale",.fraction 1 d),("scaled red",.fraction x d),("scaled blue",.fraction y d)]

/-- The displayed yes covers every passing scale. A displayed no includes one
specific passing scale for the row at which at least one original piece fails. -/
def RowObservation (x y : ℤ) (fields : Fields) : Prop :=
  let c := 2*x-y
  ∃ (good : Bool) (d : ℤ), d ≠ 0 ∧ fields = rowFields x y c d good ∧
    (∀ u : ℚ, Both u x y → Whole (u*c)) ∧ Whole ((1/(d : ℚ))*c) ∧
    (if good then ∀ u : ℚ, Whole (u*c) → Both u x y else ¬Both (1/(d : ℚ)) x y)

def failed (x y z : ℤ) (bad : ¬(2*x-y) ∣ z) (chosen : z=x ∨ z=y) : Certificate :=
  let d := testDen (2*x-y) z
  { fields := rowFields x y (2*x-y) d false, meaning := RowObservation x y, earned := by
      obtain ⟨hd,passes,fails⟩ := separate bad
      refine ⟨false,d,hd,rfl,forward x y,passes,?_⟩
      intro both
      rcases chosen with rfl | rfl
      · exact fails both.1
      · exact fails both.2 }

def rowCertificate (x y : ℤ) : Certificate :=
  let c := 2*x-y
  if hx : c ∣ x then
    if hy : c ∣ y then
      let d := if c=0 then 1 else c
      { fields := rowFields x y c d true, meaning := RowObservation x y, earned := by
          have hd : d ≠ 0 := by dsimp [d]; split <;> simp_all
          have passes : Whole ((1/(d : ℚ))*c) := by
            by_cases h : c=0
            · exact ⟨0,by simp [h]⟩
            · have hq : (c : ℚ) ≠ 0 := by exact_mod_cast h
              exact ⟨1,by simp [d,h,hq]⟩
          exact ⟨true,d,hd,rfl,forward x y,passes,fun _ hu ↦ ⟨carry hx hu,carry hy hu⟩⟩ }
    else failed x y y hy (Or.inr rfl)
  else failed x y x hx (Or.inl rfl)

def row : Specimen := fun inputs ↦ do
  return rowCertificate (← integerInput inputs "red") (← integerInput inputs "blue")

def bezoutFields (g : ℕ) (a b : ℤ) : Fields :=
  [("gcd",.integer g),("red coefficient",.integer a),("blue coefficient",.integer b)]

/-- A second entry exercises an unchanged Mathlib theorem with the same protocol. -/
def bezout : Specimen := fun inputs ↦ do
  let x ← integerInput inputs "red"
  let y ← integerInput inputs "blue"
  return { fields := bezoutFields (x.gcd y) (x.gcdA y) (x.gcdB y)
           meaning := fun fields ↦ ∃ a b : ℤ, fields = bezoutFields (x.gcd y) a b ∧
             (x.gcd y : ℤ) = x*a+y*b
           earned := ⟨x.gcdA y,x.gcdB y,rfl,Int.gcd_eq_gcd_ab x y⟩ }

end CleanPeaches.Seed
