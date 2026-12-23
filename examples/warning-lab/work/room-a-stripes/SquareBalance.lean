import MomentOrders

noncomputable section
namespace Stripes.SquareTest

/-- The coefficient of u² after replacing the multiplier by the
    offset at the allowed precision. -/
def combine (P I sig D S L R1 R2 : ℚ) :=
  P*(-L+sig*D/S*R1-sig*D*I/S^2*R2)

theorem balance {P I sig D S L R0 R1 R2 Q t z u x W w R err delta : ℚ}
    (positive : Q ≠ 0) (nonzero : S ≠ 0) (sign : sig=1 ∨ sig= -1)
    (move : x*S=I*Q*u) (step : P*(t-u)=Q*z)
    (base : R0*D=sig*S)
    (special : D*w= -sig*I*(Q*t)*(1+Q*t*L+delta))
    (ordinary : R=R0+(Q*t*R1-x*R2)+err)
    (split : W*x=w+x*R) :
    Q^2*I*(combine P I sig D S L R1 R2*u^2-z) =
      sig*D*P*x*(W-err)+P*I*Q*t*delta-
        Q^2*I*P*(t-u)*(sig*D/S*R1*u-L*(t+u)) := by
  have regroup : sig*D*P*x*(W-err)=
      sig*P*((-sig*I*(Q*t)*(1+Q*t*L+delta))+x*(sig*S+D*(Q*t*R1-x*R2))) := by
    rw [← special,← base]
    rw [ordinary] at split
    linear_combination sig*D*P*split
  have xeq := (eq_div_iff nonzero).mpr move
  have zeq : z=P*(t-u)/Q := (eq_div_iff positive).mpr (by rw [step,mul_comm])
  rw [regroup,xeq,zeq,combine]
  rcases sign with one|one <;> rw [one] <;> field_simp <;> ring

open Center Moments

/-- Common precision for the measured sum, the two remainders
    and the cost of replacing t by u. Valuations may be negative. -/
theorem keep_digits {P I Q sig D S L R1 R2 x W err t u z delta : ℚ}
    {m p g i s n : ℤ}
    (identity : Q^2*I*(combine P I sig D S L R1 R2*u^2-z) =
      sig*D*P*x*(W-err)+P*I*Q*t*delta-
        Q^2*I*P*(t-u)*(sig*D/S*R1*u-L*(t+u)))
    (two : Exact Q m) (digit : Exact P p) (index : Exact I i)
    (sg : High sig 0) (coeff : High D 0) (row : Exact S s) (cost : s ≤ p+1)
    (zero : High t 0) (whole : High u 0) (high : High W (2*m))
    (near : High x (m+i-(p+1))) (diff : High (t-u) (m-p))
    (ordinary : High err (2*m-3*g)) (special : High delta (2*m-2*g))
    (one : High R1 (-g)) (short : High L (-g))
    (valid : 0 ≤ p) (pos : p ≤ g) (room : n ≤ m-3*g-1) :
    High (combine P I sig D S L R1 R2*u^2-z) n := by
  have amount := two.sq.mul index
  have start := (((sg.mul coeff).mul digit.high).mul near).mul
    ((high.of_le (by omega : 2*m-3*g ≤ 2*m)).sub ordinary)
  have middle := (((digit.mul index).mul two).high.mul zero).mul special
  have part := (((sg.mul coeff).div row).mul one).mul whole
  have last := (amount.high.mul digit.high).mul diff
  have finish := last.mul ((part.of_le (by omega : -g-(p+1) ≤ 0+0-s+-g+0)).sub
    ((short.mul (zero.add whole)).of_le (by omega)))
  have all : High (Q^2*I*(combine P I sig D S L R1 R2*u^2-z)) (n+(2*m+i)) := by
    rw [identity]
    exact ((start.of_le (by omega)).add (middle.of_le (by omega))).sub (finish.of_le (by omega))
  simpa using (mul_scale amount).mp all

end Stripes.SquareTest
