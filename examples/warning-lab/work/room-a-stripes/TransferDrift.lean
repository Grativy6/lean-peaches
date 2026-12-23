import TransferTerms

noncomputable section
namespace Stripes.Continue
open Center Density Finset Moments Run Reflection

variable {a k l n p d N j m t s : ℕ}

def mixed (k l a d N t s : ℕ) :=
  ∑ j ∈ Moments.outside a N, ((w l j:ℚ)-w k j)/
    (((a:ℚ)+2^d*t-j)*((a:ℚ)+2^d*s-j))

theorem orders (g : Shape a n p) (lo : a < 2^d) (short : N < 2^d)
    (mem : j ∈ Moments.outside a N) :
    ∃ u : ℕ, Exact ((a:ℚ)-j) u ∧ ∀ y : ℕ, Exact ((a:ℚ)+2^d*y-j) u := by
  obtain ⟨out,cap⟩ := mem_erase.mp mem
  have lt := (mem_range_succ_iff.mp cap).trans_lt short
  obtain ⟨u,limit,price⟩ := natural_difference out.symm
  have below := limit.trans_lt (Nat.log_lt_of_lt_pow
    (by have := g.size;omega : max a j ≠ 0) (max_lt lo lt))
  exact ⟨u,price,shifted price below⟩

theorem moved_difference (g : Shape a n p) (lo : a < 2^d) (short : N < 2^d)
    (k l t s : ℕ) :
    regular l a d N s-regular k a d N s-(regular l a d N t-regular k a d N t)=
      2^d*((t:ℚ)-s)*mixed k l a d N t s := by
  simp only [regular,mixed,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro i hi
  obtain ⟨_,_,cost⟩ := orders g lo short hi
  have atT := (cost t).ne
  have atS := (cost s).ne
  rw [← sub_div,← sub_div]
  field_simp
  ring

theorem mixed_other (g : Shape a n p) (lo : a < 2^d) (short : N < 2^d)
    (mem : j ∈ Moments.outside a N) (diff : j≠2) (k l t s : ℕ) :
    High (((w l j:ℚ)-w k j)/(((a:ℚ)+2^d*t-j)*((a:ℚ)+2^d*s-j))) 0 := by
  obtain ⟨u,price,atY⟩ := orders g lo short mem
  have high := (square_difference g diff (mem_erase.mp mem).1 l k).mul price.sq.high
  rw [div_mul_cancel₀ _ price.sq.ne] at high
  exact (high.div ((atY t).mul (atY s))).of_le (by omega)

/-- Each factor of the distinguished denominator pair costs p.
    Every other contribution costs strictly more, including at p=3. -/
theorem exact_mixed (g : Shape a n p) (lo : a < 2^d)
    (fit : 2 ≤ N) (short : N < 2^d)
    (pair : Paired a m k l) (high : p < m) (t s : ℕ) :
    Exact (mixed k l a d N t s) (1-(p:ℤ)) := by
  have yes : 2 ∈ Moments.outside a N :=
    mem_erase.mpr ⟨by have := g.size;omega,mem_range_succ_iff.mpr fit⟩
  rw [mixed,← add_sum_erase _ _ yes]
  apply Exact.add
  · have base : Exact ((a:ℚ)-(2:ℕ)) p := by simpa using g.two
    have late := g.length.trans_le (g.depth_bound lo)
    have bound := (shifted base late t).mul (shifted base late s)
    convert (exact_second g pair high).div bound using 1
    omega
  apply High.sum
  intro j hj
  obtain ⟨out,mem⟩ := mem_erase.mp hj
  exact (mixed_other g lo short mem out k l t s).of_le (by have := g.gap;omega)

theorem early_linear (k a d N : ℕ) :
    2^d*regular k a d N 0 = part k a d (min k N) 1 := by
  rw [fixed,regular,part,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [atom,pow_one,Nat.cast_zero,mul_zero,add_zero,mul_one,← mul_div_assoc,mul_comm]

theorem linear_error (t : Transfer k a n p d) (cover : tri (d+1) ≤ N) (small : N < 2^d) :
    High (moment a k 1 - regular k a d N 0) d := by
  have old := t.terms.1
  have lo := (t.parent cover small).1
  have high := Moments.tail (by omega : 2 ≤ d) small lo (by decide : 1 ≤ 3)
  rw [whole,mul_one,← early_linear,← mul_sub] at high
  have power : Exact ((2:ℚ)^d) d := by simpa using pow_cost d 1
  have le : 2*d ≤ tri (d+1) := by
    unfold tri
    have : 4*d ≤ (d+1)*(d+1+1) := by nlinarith
    omega
  exact ((mul_scale power).mp high).of_le (by omega)

end Stripes.Continue
