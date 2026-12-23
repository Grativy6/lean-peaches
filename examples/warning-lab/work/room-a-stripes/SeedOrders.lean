import MomentTests

noncomputable section
namespace Stripes.Seeds
open Center Density Frequency Moments

variable {k a d e : ℕ} {u v z : ℤ}

def constantOrder (k a : ℕ) : ℤ := (a:ℤ)+(k.choose a).factorization 2

/-- The proposed depth depends only on the constant and the unscaled
    second moment. A zero second moment is rejected by Candidate. -/
def depth (k a : ℕ) :=
  (constantOrder k a - padicValRat 2 (moment a k 2)).toNat / 2

structure Candidate (k a d : ℕ) : Prop where
  within : a ≤ k
  short : a ≤ tri (d+1)
  second : moment a k 2 ≠ 0
  atDepth : d=depth k a
  linear : High (moment a k 1) (constantOrder k a-d)

theorem depth_eq (β : ℤ) (ord : Exact (moment a k 2) β)
    (low : 2*(d:ℤ)+β ≤ constantOrder k a)
    (high : constantOrder k a ≤ 2*(d:ℤ)+β+1) : d=depth k a := by
  rw [depth,ord.eq]
  omega

theorem Candidate.window (c : Candidate k a d) :
    2*(d:ℤ)+padicValRat 2 (moment a k 2) ≤ constantOrder k a ∧
    constantOrder k a ≤ 2*(d:ℤ)+padicValRat 2 (moment a k 2)+1 ∨ d=0 := by
  have eq := c.atDepth
  rw [depth] at eq
  omega

/-- Necessary conditions use no hypothesis on the rest of the tree. -/
theorem locate (old : 4 ≤ d) (seed : Seed k a d) : Candidate k a d := by
  obtain ⟨low,u,v,first,next⟩ := turn_data old seed.1 seed.2.2
  obtain ⟨le,short⟩ := le_min_iff.mp low
  obtain ⟨h,s,_,main,_,_,c,top⟩ := first.exact
  obtain ⟨t,r,_,below,_,_,c',left⟩ := next.exact
  rw [seed.2.1] at main
  rw [seed.2.2] at below
  have value : Exact (w k a:ℚ) (constantOrder k a) := weight le
  have co := value.le c.paid
  have eq := (c'.top (coeff_top below)).unique value
  have hi (j : ℕ) (pos : 0 < j) (l : j ≤ 3) :=
    unscale ((left j pos l).next.mp (coeff_above below pos))
  have lin := hi 1 (by decide) (by decide)
  have sec := exact_unscale ((top 2 (by decide) (by decide)).top (coeff_top main))
  have bound := sec.le (hi 2 (by decide) (by decide))
  exact ⟨le,short,sec.ne,depth_eq _ sec (by omega) (by omega),lin.of_le (by omega)⟩

theorem scale_high {j : ℕ} (h : High (moment a k j) (v-(d:ℤ)*j)) :
    High (whole k a d j) v := (mul_scale (pow_cost d j)).mpr h

theorem scale_exact {j : ℕ} (h : Exact (moment a k j) v) :
    Exact (whole k a d j) ((d:ℤ)*j+v) := (pow_cost d j).mul h

/-- Under a known cap every possible leading coefficient is visible
    in the readout. Their common lower bound is therefore valid. -/
theorem lower (data : Readout k a d e u) (cap : symbol k a d ≤ 2)
    (c : High (w k a:ℚ) v) (linear : High (whole k a d 1) v)
    (square : High (whole k a d 2) v) : v ≤ u := by
  obtain ⟨h,s,eq,layer,_,_,base,part⟩ := data.exact
  have lead := coeff_top layer
  rcases (show symbol k a d=0 ∨ symbol k a d=1 ∨ symbol k a d=2 by omega) with h|h|h
  · rw [h] at lead
    have := (base.top lead).le c
    omega
  · rw [h] at lead
    have := ((part 1 (by decide) (by decide)).top lead).le linear
    omega
  · rw [h] at lead
    have := ((part 2 (by decide) (by decide)).top lead).le square
    omega

theorem last_square (data : Readout k a d e u) (cap : symbol k a d ≤ 2)
    (c : High (w k a:ℚ) v) (linear : High (whole k a d 1) v)
    (square : Exact (whole k a d 2) v) : symbol k a d=2 ∧ u=v := by
  have le := lower data cap c linear square.high
  obtain ⟨h,s,eq,layer,_,_,_,part⟩ := data.exact
  have sq := part 2 (by decide) (by decide)
  have := square.le sq.paid
  refine ⟨?_,by omega⟩
  by_contra! bad
  have := square.le (sq.next.mp (coeff_above layer (by omega : symbol k a d<2)))
  omega

theorem only_constant (data : Readout k a d e u) (cap : symbol k a d ≤ 2)
    (c : Exact (w k a:ℚ) v) (linear : High (whole k a d 1) (v+1))
    (square : High (whole k a d 2) (v+1)) : symbol k a d=0 := by
  obtain ⟨h,s,_,layer,_,_,base,part⟩ := data.exact
  have le := c.le base.paid
  have lead := coeff_top layer
  rcases (show symbol k a d=0 ∨ symbol k a d=1 ∨ symbol k a d=2 by omega) with h|h|h
  · exact h
  · rw [h] at lead
    have := ((part 1 (by decide) (by decide)).top lead).le linear
    omega
  · rw [h] at lead
    have := ((part 2 (by decide) (by decide)).top lead).le square
    omega

theorem build (old : 4 ≤ d) (c : Candidate k a d) (cap : symbol k a d ≤ 2) :
    Seed k a d := by
  have small := past_tri old
  have lo := c.short.trans_lt small
  have low := le_min c.within c.short
  obtain ⟨u,parent⟩ := read_at (by omega : 2 ≤ d) (tri_mono (Nat.le_succ _)) small low
  obtain ⟨v,left⟩ := read_at (by omega : 2 ≤ d+1) le_rfl
    (by rw [pow_succ];omega : tri (d+1) < 2^(d+1)) low
  have leftCap : symbol k a (d+1) ≤ 2 := by
    have := positive_right lo old k
    have := symbol_balance k lo
    have step : size k a (d+1)+size k (a+2^d) (d+1) ≤ size k a d := Stripes.split _ _ _
    omega
  have const : Exact (w k a:ℚ) (constantOrder k a) := weight c.within
  have sec : Exact (moment a k 2) (padicValRat 2 (moment a k 2)) := ⟨c.second,rfl⟩
  obtain ⟨lowC,highC⟩ := c.window.resolve_right (by omega)
  have first := last_square parent cap (const.high.of_le (by omega))
    (scale_high (c.linear.of_le (by omega))) (scale_exact sec)
  have second := only_constant left leftCap const (scale_high (c.linear.of_le (by omega)))
    ((scale_exact sec).high.of_le (by omega))
  exact ⟨lo,first.1,second⟩

theorem seed_iff (old : 4 ≤ d) (cap : symbol k a d ≤ 2) :
    Seed k a d ↔ Candidate k a d := ⟨locate old,fun c => build old c cap⟩

end Stripes.Seeds
