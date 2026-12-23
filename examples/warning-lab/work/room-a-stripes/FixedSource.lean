import FixedCurve

noncomputable section
namespace Stripes.Fixed
open Center SquareTest Seven

variable {m b i S σ h j : ℕ} {A B C D : ℤ}

structure Source (b i S m : ℕ) where
  k : ℕ
  z : ℕ
  Y : ℕ
  depth : ℕ
  old : 4 ≤ depth
  seed : Frequency.Seed k (i+z) depth
  width : 2^m ≤ z
  size : k ≤ 2^(2*m)
  address : 2^m ∣ z
  second : 2^m ∣ Y
  line : 2^i*k=2^i*(b+Y)+S*z

def On (q : Source b i S m) (A B C D : ℤ) :=
  A*q.Y+B*(q.z:ℤ)^2+C*q.z*q.Y+D*q.Y*q.Y=0

def scale (A B : ℤ) (σ : ℕ) := -(B:ℚ)*(2:ℚ)^σ/A

theorem scale_cost (a : Exact (A:ℚ) h) (room : h ≤ σ) (u : ℤ) :
    High (scale A u σ) 0 :=
  (((integer_high _).neg.mul (exact_two _).high).div a).of_le (by omega)

theorem unscaled_depth (q : Source b i S m) (on : On q A B C D)
    (a : Exact (A:ℚ) h) (late : h < m) (t : Exact (q.z:ℚ) j) (below : m ≤ j) :
    High (q.Y:ℚ) j := by
  have linear : Exact ((A:ℚ)+C*q.z+D*q.Y) h := by
    have first := (integer_high C).mul (power_div q.address)
    have last := (integer_high D).mul (power_div q.second)
    exact (a.add (first.of_le (by omega))).add (last.of_le (by omega))
  have eq : ((A:ℚ)+C*q.z+D*q.Y)*q.Y = -(B:ℚ)*(q.z:ℚ)^2 := by
    unfold On at on
    have cast := congrArg (Int.cast : ℤ → ℚ) on
    push_cast at cast
    linear_combination cast
  have price := (integer_high B).neg.mul t.sq.high
  rw [← eq,Moments.mul_scale linear] at price
  exact price.of_le (by omega)

theorem normalized (q : Source b i S m) (on : On q A B C D)
    (a : Exact (A:ℚ) h) (room : h ≤ σ) (start : i ≤ σ) (late : σ < m) :
    Nonempty (Point b i S σ (scale A B σ) (scale A C σ) (scale A D σ) m) := by
  have pos := (Nat.two_pow_pos m).trans_le q.width
  obtain ⟨j,price⟩ := OrderTwo.exists_of_ne (show (q.z:ℤ) ≠ 0 by omega)
  have val : Exact (q.z:ℚ) j := by simpa using Run.of_order price
  have low := price.le (show (2:ℤ)^m ∣ q.z by exact_mod_cast q.address)
  have cap : j ≤ 2*m := by
    have bound : q.z ≤ 2^(2*m) := by have := (Frequency.seed_small q.seed).1;have := q.size;omega
    have high : 2^j ≤ q.z := Nat.le_of_dvd pos (by exact_mod_cast price.lower)
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (high.trans bound)
  have depth := unscaled_depth q on a (by omega) val low
  have M := exact_two σ
  have div := val.div M
  have second := depth.div M
  rw [← Nat.cast_sub (by omega : σ ≤ j)] at div second
  refine ⟨⟨q.k,q.z,q.depth,q.old,q.seed,q.width,q.size,(q.z:ℚ)/2^σ,(q.Y:ℚ)/2^σ,
    j-σ,div,by omega,by omega,second,?_,by field_simp,?_⟩⟩
  · unfold On at on
    have cast := congrArg (Int.cast : ℤ → ℚ) on
    push_cast at cast
    have nz := a.ne
    unfold scale
    field_simp
    linear_combination cast
  have line := congrArg (Nat.cast : ℕ → ℚ) q.line
  push_cast at line
  rw [pow_sub₀ (2:ℚ) (by norm_num) start]
  field_simp
  linear_combination line

theorem one_conic (start : b < i) (small : S ≤ 2^i)
    (left : A≠0) (right : B≠0) (C D : ℤ) :
    ∃ T : ℕ, ∀ m ≥ T, ∀ q : Source b i S m, ¬On q A B C D := by
  obtain ⟨h,price⟩ := OrderTwo.exists_of_ne left
  obtain ⟨j,other⟩ := OrderTwo.exists_of_ne right
  let σ := h+i
  have room : h ≤ σ := by unfold σ;omega
  have index : i ≤ σ := by unfold σ;omega
  have a : Exact (A:ℚ) h := Run.of_order price
  have v : Exact (scale A B σ) (↑(j+σ-h:ℕ)) := by
    rw [Nat.cast_sub (by omega : h ≤ j+σ),Nat.cast_add]
    exact ((exact_neg (Run.of_order other)).mul (exact_two _)).div a
  have curve : Curve (scale A B σ) (scale A C σ) (scale A D σ) (j+σ-h) :=
    ⟨v,scale_cost a room C,scale_cost a room D⟩
  obtain ⟨T,stop⟩ := conic_finite index start small curve
  refine ⟨max (σ+1) T,?_⟩
  intro m late q on
  exact stop _ (by omega : T ≤ m) (normalized q on a room index (by omega))

end Stripes.Fixed
