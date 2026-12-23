import OuterCoefficient

noncomputable section
namespace Stripes.SquareTest
open Center Slide Stride Expansion
open Window.K (ways)
open Window.Roots (places)

variable {a b i m q t z u : ℕ}

theorem Trace.offset_order (v : Trace m q b t a i z u) :
    High ((t:ℚ)-u) ((m:ℤ)-m.log2) := by
  have exact0 := (exact_two m).high.mul (nat_high z)
  rw [← v.power,add_zero] at exact0
  exact (Moments.mul_scale (exact_two m.log2)).mp exact0

theorem cut_bound (p : ℕ) : lastIndex p < 2^(p+3) := by
  have hi := Nat.two_pow_pos (p+3)
  rw [lastIndex]
  omega

theorem full_precision (v : Trace m q b t a i z u) :
    (↑(precision m):ℤ) ≤ m-3*(↑(m.log2+3:ℕ):ℤ)-1 := by
  have := (covers v.late).2
  unfold precision
  omega

/-- The required square law uses the same index limit at every
    width with this value of floor(log2 m). -/
theorem Trace.square_test (v : Trace m q b t a i z u) :
    High (coefficient m.log2 b i*(u:ℚ)^2-z) (precision m) := by
  let g := m.log2+3
  have index := v.inside.trans_lt (cut_bound _)
  have sig : High ((-1:ℚ)^b) 0 := by simpa using int_high ((-1:ℤ)^b)
  have pay : High ((↑(2^m*t:ℕ)):ℚ) m := by
    simpa using (exact_two m).high.mul (nat_high t)
  obtain ⟨s,rowVal,cheap⟩ := v.row_price
  have one : High (slopePair b i) (-(g:ℤ)) :=
    (harmonic_bound (v.new.trans index)).sub
      (harmonic_bound ((Nat.sub_le _ _).trans_lt ((Nat.sub_le _ _).trans_lt index)))
  have two := regular v.small v.new v.inside (cut_bound _) v.wide v.multiplier
    (dvd_mul_right (2^m) t) v.gap
  have first := both_factors v.multiplier pay v.wide index v.new
  have ident := v.identity
  dsimp only [coefficient] at ident
  exact keep_digits ident (exact_two m) (exact_two m.log2) (exact_two i)
    sig (int_high _) rowVal cheap (nat_high t) (nat_high u)
    (by simpa using v.sharedSum) (by simpa using v.long)
    v.offset_order two first (velocity_price b v.inside (cut_bound _))
    one (by omega) (by omega) (full_precision v)

theorem quotient_law (late : 28 ≤ m) (small : b ≤ 1)
    (lo : 2 ≤ q) (hi : q ≤ m.log2) (fit : t ≤ 2^(m-q+1))
    (short : (places (row b m t)).card ≠ row b m t) :
    ∃ a i z u, Trace m q b t a i z u ∧ 2^q ≤ i ∧
      High (coefficient m.log2 b i*(u:ℚ)^2-z) (precision m) := by
  obtain ⟨a,i,z,u,v,le⟩ := witness late small lo hi fit short
  exact ⟨a,i,z,u,v,le,v.square_test⟩

end Stripes.SquareTest
