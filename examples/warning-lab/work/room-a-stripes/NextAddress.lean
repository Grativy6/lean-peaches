import ThreeFamilies

noncomputable section
namespace Stripes.Lifted
open Center Density Frequency Finset Run Seeds Reentry Moments Window.Settling

variable {A a n b x y k l z e m q i j r u t C D W : ℕ} {β : ℤ}

/-- A second-order remainder for the step from the n-bit word A
    to A+2^n. A term at its own pole is omitted in each moment. -/
def remainder (A n k j : ℕ) : ℚ :=
  (w k j:ℚ)/(((A+2^n:ℕ):ℚ)-j) - (w k j:ℚ)/((A:ℚ)-j) +
    2^n*((w k j:ℚ)/((A:ℚ)-j)^2)

theorem Prefix.lower (p : Prefix A a n) : 2*n+3 ≤ A := by
  have t := Nat.mul_le_pow (by decide : (2:ℕ)≠1) (n-1)
  have bound := p.limits
  rcases eq_or_lt_of_le p.old with eq|le
  · omega
  have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 40 ≤ n-1)
  rw [show 2^n=2^(n-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by omega)]] at bound
  omega

theorem Prefix.three (p : Prefix A a n) (price : Exact ((A:ℚ)-j) u) :
    3*u+3 ≤ j+n := by
  have old := p.old
  by_cases eq : j=a
  · subst j
    have := price.unique (p.center (fun h => price.ne (by rw [h];simp)))
    have := p.limits
    omega
  have := three_log j
  rcases p.other eq price <;> omega

theorem Prefix.denoms (p : Prefix A a n) (x : Exact ((A:ℚ)-j) i)
    (z : Exact (((A+2^n:ℕ):ℚ)-j) u) :
    2*i+u+3 ≤ j+n := by
  by_cases small : i < n
  · have price : Exact (((A+2^n:ℕ):ℚ)-j) i := by
      push_cast;exact moved_pole x small
    have := price.unique z
    have := p.three x
    omega
  have low := p.limits.2.2.2.1
  have dv : j ≡ A [MOD 2^n] := by
    apply Nat.modEq_iff_dvd.mpr
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact high_int.mp (by simpa using x.high.of_le (by omega : (n:ℤ) ≤ i))
  have large : 2^n ≤ j := by
    by_contra! bad
    exact x.ne (by rw [dv.eq_of_lt_of_lt bad low];simp)
  have after : A+2^n < 2^(n+1) := by rw [pow_succ];omega
  have size := Nat.le_log_of_pow_le (by decide : 1 < 2) large
  have extra := Nat.log_lt_of_lt_pow (by omega : A+2^n≠0) after
  obtain ⟨t,le,X⟩ := natural_difference
    (show A≠j from fun h => x.ne (by rw [h];simp))
  obtain ⟨s,top,Z⟩ := natural_difference
    (show A+2^n≠j from fun h => z.ne (by rw [h];simp))
  have := x.unique X
  have := z.unique Z
  rw [max_eq_right (by omega : A ≤ j)] at le
  have := three_log j
  have := p.old
  rcases le_total j (A+2^n) with l|l
  · rw [max_eq_left l] at top;omega
  rw [max_eq_right l] at top;omega

theorem Prefix.error (p : Prefix A a n) (h : j ≤ k) :
    High (remainder A n k j) ((n:ℤ)+3) := by
  have power : Exact ((2:ℚ)^n) n := by simpa using pow_cost n 1
  have price := weight h
  have lower := p.lower
  unfold remainder
  by_cases fst : j=A
  · subst j
    push_cast
    rw [sub_self,add_sub_cancel_left]
    simpa using (price.div power).high.of_le (by omega : (n:ℤ)+3 ≤ _)
  by_cases snd : j=A+2^n
  · subst j
    have := Nat.two_pow_pos n
    have neg : Exact ((A:ℚ)-((A+2^n:ℕ):ℚ)) n := by
      rw [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,sub_add_cancel_left]
      exact ⟨neg_ne_zero.mpr power.ne,by rw [padicValRat.neg,power.eq]⟩
    rw [sub_self,div_zero,zero_sub]
    exact (price.div neg).high.neg.of_le (by omega) |>.add
      ((power.high.mul (price.div neg.sq).high).of_le (by omega))
  obtain ⟨i,_,X⟩ := natural_difference (Ne.symm fst)
  obtain ⟨u,_,Y⟩ := natural_difference (Ne.symm snd)
  have bound := p.denoms X Y
  have eq := ((power.sq.mul price).div (X.sq.mul Y)).high.of_le (by omega : (n:ℤ)+3 ≤ _)
  convert eq using 1
  have := X.ne
  have := Y.ne
  field_simp
  push_cast
  ring

end Stripes.Lifted
