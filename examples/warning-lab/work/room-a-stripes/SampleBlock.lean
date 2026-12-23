import SampleScale

noncomputable section
namespace Stripes.SquareTest
open Center Slide Expansion
open Moments (high_int)
open Window.K (ways)

variable {b i p s a m q t z u w : ℕ}

/-- Same cut for the derivative sum as coefficient p b i.
    Only the leading power is set by the sample size. -/
def priceAt (p s b i : ℕ) :=
  combine (2^s) (2^i) ((-1)^b) (den i b) (ways i b) (slopePair b i)
    (velocity b i (lastIndex p)) (oldSquare b i)

theorem price_parts (small : b ≤ 1) (before : b < i) (pos : 1 ≤ s)
    (short : i < 2^(s+1)) (p : ℕ) :
    High (slopePair b i) (-(s:ℤ)) ∧
    High (((-1:ℚ)^b*(den i b:ℚ)/(ways i b:ℚ))*velocity b i (lastIndex p)) (-(s:ℤ)) ∧
    High (priceAt p s b i) 0 := by
  obtain ⟨low,_,last⟩ := coefficients small before pos short
  obtain ⟨r,ord⟩ := OrderTwo.exists_of_ne (show (ways i b:ℤ)≠0 by
    exact_mod_cast (Window.K.positive _ _).ne')
  have rate : 2^r ∣ ways i b := by exact_mod_cast ord.lower
  have d : Exact (ways i b:ℚ) r := by simpa using Run.of_order ord
  have sign : High ((-1:ℚ)^b) 0 := by simpa using int_high ((-1)^b)
  have middle : High (((-1:ℚ)^b*(den i b:ℚ)/(ways i b:ℚ))*velocity b i (lastIndex p))
      (-(s:ℤ)) :=
    (((sign.mul (den_low small before)).div d).mul (cost_one small rate short _)).of_le (by omega)
  exact ⟨low,middle,((exact_two s).high.mul ((low.neg.add middle).sub last)).of_le (by omega)⟩

theorem scale_price (le : s ≤ p) (b i : ℕ) :
    coefficient p b i=2^(p-s)*priceAt p s b i := by
  unfold coefficient priceAt combine
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel le]

/-- A sample in [2^s,2^(s+1)) can use only every 2^(p-s)-th block.
    The first, weaker square congruence already decides this. -/
theorem Trace.coarsen (v : Trace m q b t a i z u) (pos : 1 ≤ s)
    (top : i < 2^(s+1)) (le : s ≤ m.log2) :
    ∃ w : ℕ, 0 < w ∧ z=2^(m.log2-s)*w ∧ t=2^(m-s)*w+u := by
  have wide := (covers v.late).2
  have first := (price_parts v.small v.new pos top m.log2).2.2
  have bound : High (coefficient m.log2 b i*(u:ℚ)^2) (↑(m.log2-s:ℕ)) := by
    rw [scale_price le,sq (u:ℚ)]
    exact (((exact_two (m.log2-s)).high.mul first).mul ((nat_high u).mul (nat_high u))).of_le (by omega)
  have last := v.square_test.of_le (show (↑(m.log2-s:ℕ):ℤ) ≤ precision m by unfold precision;omega)
  have high : High ((z:ℤ):ℚ) (↑(m.log2-s:ℕ)) := by simpa using bound.sub last
  have div : 2^(m.log2-s) ∣ z := by exact_mod_cast (high_int.mp high)
  obtain ⟨w,eq⟩ := div
  have live : 0 < w := by
    have := v.nz
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad,mul_zero] at eq
    omega
  refine ⟨w,live,eq,?_⟩
  rw [v.form,eq,length,← mul_assoc,← pow_add,show m-m.log2+(m.log2-s)=m-s by omega]

theorem block_equation (fit : s ≤ m) (form : t=2^(m-s)*w+u) :
    2^s*((t:ℚ)-u)=2^m*(w:ℚ) := by
  rw [form]
  push_cast
  rw [add_sub_cancel_right,← mul_assoc,← pow_add,Nat.add_sub_of_le fit]

theorem Trace.sample_identity (v : Trace m q b t a i z u) (fit : s ≤ m)
    (form : t=2^(m-s)*w+u) :
    let J := lastIndex m.log2
    let N := 2^m*t
    let P := (2:ℚ)^s
    let Q := (2:ℚ)^m
    let I := (2:ℚ)^i
    let D := (den i b:ℚ)
    let S := (ways i b:ℚ)
    let x := (a:ℚ)-i
    let sig := (-1:ℚ)^b
    Q^2*I*(priceAt m.log2 s b i*(u:ℚ)^2-w) =
      sig*D*P*x*(shortMoment (row b m t) a J-regularError a b i J N) +
      P*I*Q*t*specialError N b i -
        Q^2*I*P*(t-u:ℚ)*(sig*D/S*velocity b i J*u-slopePair b i*(t+u)) := by
  dsimp only
  rw [priceAt,row,add_comm b (2^m*t)]
  refine balance (R:=rest a (2^m*t+b) (lastIndex m.log2) i)
    (R0:=rest i b (lastIndex m.log2) i)
    (by positivity) (by exact_mod_cast (Window.K.positive i b).ne')
    (fixed_sign b) v.addressQ (block_equation fit form) ?_ ?_ ?_ (unscaled v.inside v.away _)
  · rw [without v.inside v.new,pole_value v.new]
  · simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using special_value v.new v.multiplier
  · rw [regularError]
    push_cast
    ring

theorem Trace.local_square (v : Trace m q b t a i z u)
    (low : 2 ≤ s) (base : 2^s ≤ i) (top : i < 2^(s+1))
    (le : s ≤ m.log2) (form : t=2^(m-s)*w+u) :
    High (priceAt m.log2 s b i*(u:ℚ)^2-w) (↑(m-s:ℕ)) := by
  have enough := v.wide
  have sig : High ((-1:ℚ)^b) 0 := by simpa using int_high ((-1)^b)
  have pay : High ((↑(2^m*t:ℕ)):ℚ) m := by simpa using (exact_two m).high.mul (nat_high t)
  obtain ⟨short,one,_⟩ := price_parts v.small v.new (by omega) top m.log2
  have first := strong_factors v.multiplier pay (by omega) top v.new
  have step : High ((t:ℚ)-u) ((m:ℤ)-s) := by
    have exact0 := (exact_two m).high.mul (nat_high w)
    rw [← block_equation (by omega) form,add_zero] at exact0
    exact (Moments.mul_scale (exact_two s)).mp exact0
  have ident := v.sample_identity (by omega) form
  dsimp only [priceAt] at ident
  exact keep_more ident (exact_two m) (exact_two s) (exact_two i)
    sig (den_low v.small v.new) (nat_high t) (nat_high u) (by simpa using v.sharedSum)
    (by simpa using (v.distance low base top).2) step (v.sample_sum low base top)
    first one short (by omega) (by omega)

end Stripes.SquareTest
