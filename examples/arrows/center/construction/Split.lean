import Seven
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Seven
noncomputable section
local notation "φ" => Real.goldenRatio
local notation "ρ" => Real.sqrt 2

def val (x : C) : ℝ := x.a + x.b*φ + x.c*ρ + x.d*φ*ρ

theorem value_add (p q : C) : val (p.add q) = val p + val q := by
  simp only [val,C.add,Int.cast_add]; ring

theorem value_neg (p : C) : val p.neg = -val p := by
  simp only [val,C.neg,Int.cast_neg]; ring

theorem value_mul (p q : C) : val (mul p q) = val p * val q := by
  rcases p with ⟨a,b,c,d⟩
  rcases q with ⟨e,f,g,h⟩
  simp only [val,mul]
  push_cast
  linear_combination
    -((b + (d:ℝ)*ρ) * (f + (h:ℝ)*ρ)) * Real.goldenRatio_sq
    - ((c:ℝ)*g + (d:ℝ)*h + ((c:ℝ)*h + (d:ℝ)*g + (d:ℝ)*h)*φ) *
      (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))

theorem inner (p q : Vec) :
    val (dot p q) =
      val p.x * val q.x + val p.y * val q.y + val p.z * val q.z := by
  simp only [dot,value_add,value_mul]

/-- The two perpendicular planar directions have squared norm three. -/
theorem unit_length : (φ-1)^2 + φ^2 = 3 := by linarith [Real.goldenRatio_sq]

/-- The two coordinates on the common tail of the first two axes. -/
theorem earn_sqrt (k l : ℝ) (eq : k^2+l^2=1) (proj : (φ-1)*k+φ*l= -1) :
    (φ*k-(φ-1)*l)^2 = 2 := by
  have a : (φ*k-(φ-1)*l)^2 + ((φ-1)*k+φ*l)^2 =
      ((φ-1)^2+φ^2)*(k^2+l^2) := by ring
  rw [unit_length,eq,proj] at a
  linarith

theorem realizes_sqrt :
    (val K / 3)^2 + (val L / 3)^2 = 1 ∧
    (φ-1)*(val K / 3) + φ*(val L / 3) = -1 ∧
    φ*(val K / 3) - (φ-1)*(val L / 3) = ρ := by
  have k : val K / 3 = ((-(φ-1)) + ρ*φ)/3 := by
    norm_num [val,K]; ring
  have l : val L / 3 = (-φ-ρ*(φ-1))/3 := by
    norm_num [val,L]; ring
  rw [k,l]
  refine ⟨?_,?_,?_⟩
  · linear_combination ((1+ρ^2)/9)*unit_length + (1/3:ℝ) * (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))
  · linear_combination (-1/3:ℝ)*unit_length
  · linear_combination (ρ/3)*unit_length


theorem pair_zero (m n : ℤ) (h : (m:ℝ) + (n:ℝ)*φ = 0) : m=0 ∧ n=0 := by
  by_cases hn : n=0
  · rw [hn] at h
    exact ⟨by simpa using h,hn⟩
  · exfalso
    apply Real.goldenRatio_irrational.ne_rational (-m) n
    rw [eq_div_iff (by exact_mod_cast hn : (n:ℝ) ≠ 0)]
    push_cast
    linarith

/-- The two equations are the coefficients of (a+bφ)^2 = 2(c+dφ)^2.
Both a and b are even. Exchange the pair and halve the old left pair. -/
theorem descent (n : Nat) (a b c d : ℤ)
    (bound : a.natAbs+b.natAbs+c.natAbs+d.natAbs ≤ n)
    (h : a^2+b^2=2*(c^2+d^2)) (g : 2*(a*b)+b^2=2*(2*(c*d)+d^2)) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  induction n generalizing a b c d with
  | zero => omega
  | succ n ih =>
    have eb : Even b := (Int.even_pow.mp
      (show Even (b^2) by rw [Int.even_iff]; omega)).1
    have w : Even (b^2) := Int.even_pow.mpr ⟨eb,by decide⟩
    have ea : Even a := (Int.even_pow.mp
      (show Even (a^2) by rw [Int.even_iff] at w ⊢; omega)).1
    obtain ⟨x,hx⟩ := even_iff_two_dvd.mp ea
    obtain ⟨y,hy⟩ := even_iff_two_dvd.mp eb
    subst a; subst b
    rw [Int.natAbs_mul,Int.natAbs_mul] at bound
    norm_num at bound
    by_cases e : x=0 ∧ y=0
    · obtain ⟨rfl,rfl⟩ := e
      exact ⟨by decide,by decide,by nlinarith,by nlinarith⟩
    · have r := ih c d x y (by omega) (by linarith) (by linarith)
      omega

theorem scalar_zero (p : C) (h : val p = 0) : p = O := by
  rcases p with ⟨a,b,c,d⟩
  change (a:ℝ)+b*φ+c*ρ+d*φ*ρ = 0 at h
  have eq : (((a:ℝ)+b*φ))^2 = 2*((c:ℝ)+d*φ)^2 := by
    rw [show (a:ℝ)+b*φ = -ρ*((c:ℝ)+d*φ) by linarith, mul_pow,neg_sq,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have r := pair_zero (a^2+b^2-2*(c^2+d^2)) (2*(a*b)+b^2-2*(2*(c*d)+d^2)) (by
    push_cast
    linear_combination eq - ((b:ℝ)^2-2*(d:ℝ)^2)*Real.goldenRatio_sq)
  obtain ⟨rfl,rfl,rfl,rfl⟩ := descent _ a b c d (le_refl _)
    (sub_eq_zero.mp r.1) (sub_eq_zero.mp r.2)
  rfl

theorem faithful : Function.Injective val := by
  intro p q eq
  have z := scalar_zero (p.sub q) (by rw [C.sub,value_add,value_neg,eq]; ring)
  cases p; cases q
  simp [C.sub,C.neg,C.add,O] at z
  congr 1 <;> omega

end
end Seven
