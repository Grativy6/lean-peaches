import RationalLift
import AddressCost

noncomputable section
namespace Stripes.Run
open Center Density Frequency Finset Seeds

variable {a n p k b e d : ℕ}

/-- The first bit above parity is forced before either child can
    claim the place. -/
theorem Shape.forced_bit (g : Shape a n p) (parity : b < 2) (same : k%2=b)
    (high : High (moment a k 1) 0) :
    OrderTwo (p-2) ((k-b:ℕ):ℤ) ∧ Exact (w k 2:ℚ) ((p:ℤ)-1) := by
  have first := g.initial parity
  have le : b ≤ k := same ▸ Nat.mod_le _ _
  have positive : b < k := by
    by_contra! bad
    rw [bad.antisymm le] at high
    have := first.le high
    omega
  obtain ⟨e,ord⟩ := OrderTwo.exists_of_ne (show ((k-b:ℕ):ℤ) ≠ 0 by omega)
  have low : 1 ≤ e := ord.le (by
    rw [pow_one]
    exact_mod_cast (Nat.modEq_iff_dvd' le).mp (show b ≡ k [MOD 2] from
      (Nat.mod_eq_of_lt parity).trans same.symm))
  have sign : Exact (-moment a b 1) (-1) :=
    ⟨neg_ne_zero.mpr first.ne,by rw [padicValRat.neg,first.eq]⟩
  have known := sign.add high
  rw [add_comm,← sub_eq_add_neg] at known
  have moved := g.change b low ord
  rw [Nat.sub_add_cancel le] at moved
  have eq := moved.unique known
  have cost := second_change b low ord
  rw [Nat.sub_add_cancel le,show w b 2=0 by simp [w,Nat.choose_eq_zero_of_lt parity],
    Int.cast_zero,sub_zero] at cost
  exact ⟨by rwa [show p-2=e by omega],by rwa [show (p:ℤ)-1=e+1 by omega]⟩

theorem Shape.second (g : Shape a n p) (high : High (moment a k 1) 0) :
    Exact (moment a k 2) (-((p:ℤ)+1)) := by
  obtain ⟨_,price⟩ := g.forced_bit (Nat.mod_lt k (by decide : 0 < 2)) rfl high
  have le : 2 ≤ k := by
    by_contra! short
    exact price.ne (by simp [w,Nat.choose_eq_zero_of_lt short])
  have mem : 2 ∈ (range (k+1)).erase a :=
    mem_erase.mpr ⟨by have := g.size;omega,mem_range_succ_iff.mpr le⟩
  rw [moment,← add_sum_erase _ _ mem]
  apply Exact.add
  · rw [Nat.cast_ofNat,show -((p:ℤ)+1)=(p:ℤ)-1-2*p by omega]
    exact price.div g.two.sq
  · apply High.sum
    intro j hj
    obtain ⟨away,inSet⟩ := mem_erase.mp hj
    obtain ⟨out,bound⟩ := mem_erase.mp inSet
    exact (g.other_second (mem_range_succ_iff.mp bound) away out).of_le (by have := g.gap;omega)

def cost (k a : ℕ) := a+(k.choose a).factorization 2
def level (k a p : ℕ) := (cost k a+p+1)/2

theorem Shape.level_eq (g : Shape a n p) (high : High (moment a k 1) 0) :
    depth k a=level k a p := by
  rw [depth,(g.second high).eq,constantOrder,level,cost]
  omega

theorem Shape.position (g : Shape a n p) (c : Candidate k a d) :
    d=level k a p ∧ (k-k%2).factorization 2=p-2 := by
  have lo : High (moment a k 1) 0 :=
    c.precision.of_le (by
      have := Lift.log_bound (by have := g.size;omega : 0 < a)
      omega)
  have price := (g.forced_bit (Nat.mod_lt k (by decide : 0 < 2)) rfl lo).1
  have nz : 0 < k-k%2 := by have := price.ne_zero;omega
  exact ⟨c.atDepth.trans (g.level_eq lo),(Address.nat_price nz).unique price⟩

theorem Shape.mature (g : Shape a n p) (k : ℕ) : n < level k a p := by
  have base : 2^(n-1)+2 ≤ a := by
    have le := Nat.pow_le_pow_right (by decide : 0<2) (by have := g.length;omega : p ≤ n-1)
    have eq : 2^n=2^(n-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by have := g.length;omega)]
    have := g.form
    omega
  have twice : 2*(n-1) ≤ 2^(n-1) := Nat.mul_le_pow (by decide) _
  have := g.gap
  unfold level cost
  omega

end Stripes.Run
