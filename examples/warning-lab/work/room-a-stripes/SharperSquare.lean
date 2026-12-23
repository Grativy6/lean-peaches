import IntegralCoefficient
import SquareCriterion

noncomputable section
namespace Stripes.SquareTest
open Center Finset Slide Expansion
open Moments (high_int mul_scale)
open Window.K (ways)

variable {a b m t i z u p q : ℕ}

theorem Trace.paid (v : Trace m q b t a i z u) :
    High ((a:ℚ)-i) ((m:ℤ)+i-(m.log2+b:ℕ)) := by
  obtain ⟨r,ord⟩ := OrderTwo.exists_of_ne (show (ways i b:ℤ)≠0 by
    exact_mod_cast (Window.K.positive _ _).ne')
  have d : Exact (ways i b:ℚ) r := by simpa using Run.of_order ord
  have lim := cheap v.small (by exact_mod_cast ord.lower : 2^r ∣ ways i b) v.short
  have h := ((exact_two i).mul (exact_two m)).high.mul (nat_high u)
  rw [← v.addressQ,mul_comm] at h
  exact ((mul_scale d).mp h).of_le (by omega)

theorem keep_more {P I Q sig D S L R1 R2 x W err t u z delta : ℚ}
    {m p i n b : ℤ}
    (identity : Q^2*I*(combine P I sig D S L R1 R2*u^2-z) =
      sig*D*P*x*(W-err)+P*I*Q*t*delta-
        Q^2*I*P*(t-u)*(sig*D/S*R1*u-L*(t+u)))
    (two : Exact Q m) (digit : Exact P p) (index : Exact I i)
    (sg : High sig 0) (coeff : High D b)
    (zero : High t 0) (whole : High u 0) (high : High W (2*m))
    (near : High x (m+i-(p+b))) (diff : High (t-u) (m-p))
    (ordinary : High err (2*m-p)) (special : High delta (2*m-2*p))
    (one : High (sig*D/S*R1) (-p)) (short : High L (-p))
    (valid : 0 ≤ p) (room : n=m-p) :
    High (combine P I sig D S L R1 R2*u^2-z) n := by
  have amount := two.sq.mul index
  have start := (((sg.mul coeff).mul digit.high).mul near).mul
    ((high.of_le (by omega : 2*m-p ≤ 2*m)).sub ordinary)
  have middle := (((digit.mul index).high.mul two.high).mul zero).mul special
  have last := (amount.high.mul digit.high).mul diff
  have finish := last.mul ((one.mul whole).sub (short.mul (zero.add whole)))
  have all : High (Q^2*I*(combine P I sig D S L R1 R2*u^2-z)) (n+(2*m+i)) := by
    rw [identity]
    exact ((start.of_le (by omega)).add (middle.of_le (by omega))).sub (finish.of_le (by omega))
  simpa using (mul_scale amount).mp all

/-- Only floor(log₂ m) digits are lost in the entire square law.
    This is the same order that separates adjacent blocks. -/
theorem Trace.sharp (v : Trace m q b t a i z u) (wide : 2*m.log2 ≤ i) :
    High (coefficient m.log2 b i*(u:ℚ)^2-z) (↑(m-m.log2:ℕ)) := by
  have low := (covers v.late).1
  have pos := v.multiplier
  have sg : High ((-1:ℚ)^b) 0 := by simpa using int_high ((-1)^b)
  have pay : High ((↑(2^m*t:ℕ)):ℚ) m := by simpa using (exact_two m).high.mul (nat_high t)
  obtain ⟨short,one,_⟩ := coefficients v.small v.new (by omega) v.short
  have regular := sharper_sum v.small v.new v.inside (cut_bound _) low v.short
    wide v.wide pos (dvd_mul_right (2^m) t) v.gap (by simpa using v.long)
  have enough := v.wide
  have first := strong_factors pos pay (by omega) v.short v.new
  have ident := v.identity
  dsimp only [coefficient] at ident
  exact keep_more ident (exact_two m) (exact_two m.log2) (exact_two i)
    sg (den_low v.small v.new) (nat_high t) (nat_high u) (by simpa using v.sharedSum)
    (by simpa using v.paid) v.offset_order regular first one short (by omega) (by omega)

end Stripes.SquareTest
