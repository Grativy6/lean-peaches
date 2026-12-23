import TransferDrift

noncomputable section
namespace Stripes.Continue
open Center Density Moments Run Reflection

variable {k l a d p n N i y : ℕ}

theorem fits (t : Transfer k a n p d) (cover : tri (d+1) ≤ N) : 2 ≤ N := by
  have := (tri_mono (by have := t.terms.1;omega : 2 ≤ d+1)).trans cover
  have : tri 2=3 := by decide
  omega

theorem large_regular (t : Transfer k a n p d)
    (pair : Paired a (precision a (Run.cost k a) d) k l) (large : a ≤ l)
    (cover : tri (d+1) ≤ N) (short : N < 2^d) :
    High (regular l a d N 0 - regular k a d N 0) ((baseOrder d p:ℤ)-d+4) := by
  have high := (high_inputs t pair large).2
  have more := t.reflect (pair.reduce (by unfold precision;omega : d ≤ precision a (Run.cost k a) d))
  have room : (baseOrder d p:ℤ)-d+4 ≤ d := by
    have := t.terms.1
    have := t.shape.gap
    unfold baseOrder;omega
  have other := ((linear_error more cover short).sub (linear_error t cover short)).of_le room
  convert high.sub other using 1
  ring

/-- The reflected right reading changes at the first bit above
    the transfer condition, for either odd input. -/
theorem long_flip (t : Transfer k a n p d)
    (pair : Paired a (precision a (Run.cost k a) d) k l) (large : a ≤ l)
    (cover : tri (d+1) ≤ N) (short : N < 2^d) (odd : Odd y) :
    Exact (read l a d N y-read k a d N y) ((baseOrder d p:ℤ)+2) := by
  have low := t.terms.2.1
  have power : Exact ((2:ℚ)^d) d := by simpa using pow_cost d 1
  have unit := odd_price odd
  have neg : Exact (((0:ℕ):ℚ)-y) 0 := by
    rw [Nat.cast_zero,zero_sub]
    exact ⟨neg_ne_zero.mpr unit.ne,by rw [padicValRat.neg,unit.eq]⟩
  have lead := power.mul ((power.mul neg).mul
    (exact_mixed t.shape t.seed.1 (fits t cover) short pair (by unfold precision;omega) 0 y))
  rw [show (d:ℤ)+(d+0+(1-p))=(baseOrder d p:ℤ)+2 by unfold baseOrder;omega] at lead
  have linear := power.high.mul (large_regular t pair large cover short)
  have constant := ((high_inputs t pair large).1.div unit)
  have step := moved_difference t.shape t.seed.1 short k l 0 y
  rw [← step] at lead
  convert lead.add ((linear.of_le (by omega : (baseOrder d p:ℤ)+2+1 ≤
    (d:ℤ)+((baseOrder d p:ℤ)-d+4))).add (constant.of_le (by omega))) using 1
  unfold read
  ring

theorem flip (t : Transfer k a n p d) (pair : Paired a (d+1) k l)
    (cover : tri (d+1) ≤ N) (short : N < 2^d) (odd : Odd y) :
    Exact (read l a d N y-read k a d N y) ((baseOrder d p:ℤ)+2) := by
  obtain ⟨x,large,aux⟩ := representatives a k (precision a (Run.cost k a) d)
  have first := long_flip t aux large cover short odd
  have eq := (aux.reduce (by unfold precision;omega : d+1 ≤ precision a (Run.cost k a) d)).partner pair
  have same : x%2^d=l%2^d := Nat.ModEq.of_dvd (pow_dvd_pow 2 (Nat.le_succ d))
    (show x ≡ l [MOD 2^(d+1)] from eq)
  have now := t.reflect (aux.reduce (by unfold precision;omega : d ≤ precision a (Run.cost k a) d))
  have price := (now.same_bits (fits t cover) short odd same 1).mpr eq
  have next := first.add (price.of_le (by omega))
  rwa [add_comm,sub_add_sub_cancel] at next

theorem opposite (t : Transfer k a n p d) (pair : Paired a (d+1) k l)
    (cover : tri (d+1) ≤ N) (short : N < 2^d) (i : ℕ) :
    checkAt l a d N p i 1 ↔ ¬checkAt k a d N p i 1 := by
  have cost := flip t pair cover short (show Odd (1+2*i) from ⟨i,by omega⟩)
  have initial := t.minimum cover short i
  unfold checkAt at *
  rw [show ((baseOrder d p+2+1:ℕ):ℤ)=(baseOrder d p:ℤ)+2+1 by omega]
  constructor
  · intro first second
    have := cost.le (first.sub second)
    omega
  intro miss
  rw [show ((baseOrder d p+2+0:ℕ):ℤ)=(baseOrder d p:ℤ)+2 by omega] at initial
  simpa using cancel_equal cost (visible initial miss)

end Stripes.Continue
