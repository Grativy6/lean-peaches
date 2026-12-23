import RunShift

noncomputable section
namespace Stripes.Run
open Center Moments

variable {a n p k b e N : ℕ} {x y : ℚ} {u : ℤ}

theorem integer_order {z : ℤ} (h : Exact (z:ℚ) u) :
    ∃ t : ℕ, (t:ℤ)=u ∧ OrderTwo t z := by
  obtain ⟨t,ord⟩ := OrderTwo.exists_of_ne (show z ≠ 0 by exact_mod_cast h.ne)
  exact ⟨_,(of_order ord).unique h,ord⟩

theorem cancel_equal (left : Exact x u) (right : Exact y u) :
    High (x+y) (u+1) := by
  let d : ℤ := (x.den:ℤ)*y.den
  have dx : (d:ℚ)*x=((x.num*(y.den:ℤ):ℤ):ℚ) := by
    simp only [d,Int.cast_mul,Int.cast_natCast]
    have := (div_eq_iff (by exact_mod_cast x.den_nz : (x.den:ℚ)≠0)).mp x.num_div_den
    rw [this];ring
  have dy : (d:ℚ)*y=((y.num*(x.den:ℤ):ℤ):ℚ) := by
    simp only [d,Int.cast_mul,Int.cast_natCast]
    have := (div_eq_iff (by exact_mod_cast y.den_nz : (y.den:ℚ)≠0)).mp y.num_div_den
    rw [this];ring
  have nz : d≠0 := mul_ne_zero (by exact_mod_cast x.den_nz) (by exact_mod_cast y.den_nz)
  obtain ⟨t,h⟩ := OrderTwo.exists_of_ne nz
  have hq := of_order h
  have l := hq.mul left
  have r := hq.mul right
  rw [dx] at l
  rw [dy] at r
  obtain ⟨i,eq,first⟩ := integer_order l
  obtain ⟨j,eq',second⟩ := integer_order r
  rw [show j=i by omega] at second
  have even := Lift.cancel_units first (y:=y.num*(x.den:ℤ)+x.num*(y.den:ℤ)) (by
    rw [add_sub_cancel_right];exact second)
  have enough : High ((d:ℚ)*(x+y)) ((i+1:ℕ):ℤ) := by
    rw [mul_add,dx,dy,add_comm,← Int.cast_add,high_int]
    exact even
  exact ((mul_scale hq).mp enough).of_le (by omega)

theorem Shape.initial (g : Shape a n p) (parity : b < 2) : Exact (moment a b 1) (-1) := by
  have first : Exact (1/(a:ℚ)) (-1) := by
    have one := of_order (OrderTwo.pow 0)
    simpa using one.div g.zero
  have large := g.size.2.2
  have drop : (Finset.range (b+1)).erase a=Finset.range (b+1) :=
    Finset.erase_eq_of_notMem (by rw [Finset.mem_range];omega)
  rw [moment,drop]
  rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
  · simpa [Finset.sum_range_succ,w] using first
  · have unit : Exact ((a:ℚ)-1) 0 := by
      have ne : Exact (-(1:ℚ)) 0 := by simpa using of_order (OrderTwo.pow 0).neg
      simpa [sub_eq_add_neg,add_comm] using ne.add g.zero.high
    have term := (of_order (OrderTwo.signed_pow 1)).div unit
    simpa [Finset.sum_range_succ,w] using first.add (term.high.of_le (by norm_num))

/-- The high-order test admits exactly one input word of each
    parity at every requested precision. -/
theorem Shape.lift (g : Shape a n p) (parity : b < 2) (e : ℕ) (low : 1 ≤ e) :
    ∃ x < 2^e, x%2=b ∧ High (moment a x 1) ((e:ℤ)+1-p) := by
  induction e,low using Nat.le_induction with
  | base =>
    have := g.gap
    exact ⟨b,parity,Nat.mod_eq_of_lt parity,(g.initial parity).high.of_le (by omega)⟩
  | succ i hi ih =>
    obtain ⟨x,small,rem,old⟩ := ih
    have even : 2 ∣ 2^i := dvd_pow_self _ (by omega)
    have next : ((i+1:ℕ):ℤ)+1-p=((i:ℤ)+1-p)+1 := by omega
    rw [pow_succ,next]
    by_cases enough : High (moment a x 1) ((i:ℤ)+1-p+1)
    · exact ⟨x,by omega,rem,enough⟩
    have delta := g.change x hi (N:=2^i) (by
      rw [Nat.cast_pow,Nat.cast_ofNat];exact OrderTwo.pow i)
    have hit := cancel_equal delta (visible old enough)
    rw [sub_add_cancel] at hit
    exact ⟨2^i+x,by omega,by rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd even,zero_add,Nat.mod_mod,rem],hit⟩

theorem Shape.word (g : Shape a n p) (parity : b < 2) (e : ℕ) (low : 1 ≤ e) :
    ∃ x < 2^e, x%2=b ∧ ∀ k, k%2=b →
      (High (moment a k 1) ((e:ℤ)+1-p) ↔ k%2^e=x) := by
  obtain ⟨x,lt,rem,hit⟩ := g.lift parity e low
  refine ⟨x,lt,rem,fun k hk => ?_⟩
  rw [← Nat.mod_eq_of_lt lt,eq_comm (a:=k%2^e),← g.reflect (rem.trans hk.symm)]
  exact ⟨fun h => h.sub hit,fun h => by simpa using h.add hit⟩

end Stripes.Run
