import MomentTail

noncomputable section
namespace Stripes.Moments
open Center Density

variable {k a d j : ℕ} {v : ℤ}

theorem unscale (h : High (whole k a d j) v) :
    High (moment a k j) (v-(d:ℤ)*j) := (mul_scale (pow_cost d j)).mp h

theorem exact_unscale (h : Exact (whole k a d j) v) :
    Exact (moment a k j) (v-(d:ℤ)*j) := by
  have q := pow_cost d j
  have p := h.div q
  rw [whole,mul_div_cancel_left₀ _ q.ne] at p
  exact p

/-- Record the precision and the normalized polynomial for all four
    visible coefficients. The same truncation works on the left. -/
structure Readout (k a d e : ℕ) (v : ℤ) : Prop where
  low : a ≤ min k e
  exact : ∃ h s : ℕ, v=(h:ℤ)-s ∧
    Layer (onDisk a d (segment k (min k e))) h (symbol k a d) ∧
    totalCost a d (min k e)=d+s ∧ h ≤ s+e ∧
    Link (atQ (onDisk a d (segment k (min k e))) 0) (w k a:ℚ) h s ∧
    ∀ j, 1 ≤ j → j ≤ 3 →
      Link (atQ (onDisk a d (segment k (min k e))) j) (whole k a d j) h s

theorem read_at {e : ℕ} (base : 2 ≤ d) (enough : tri d ≤ e)
    (small : e < 2^d) (low : a ≤ min k e) : ∃ v, Readout k a d e v := by
  obtain ⟨h,s,g,den,total,price⟩ :=
    shorten_one (by omega : a < 2^d) low small enough
  exact ⟨_,low,h,s,rfl,g,total,price,full_links base small low g den price⟩

theorem turn_data (old : 4 ≤ d) (lo : a < 2^d) (left : symbol k a (d+1)=0) :
    a ≤ min k (tri (d+1)) ∧
    ∃ u v, Readout k a d (tri (d+1)) u ∧ Readout k a (d+1) (tri (d+1)) v := by
  have low : a < 2^(d+1) := by rw [pow_succ];omega
  have weak := (symbol_zero low).mp left
  have small := past_tri old
  have cut := le_min weak.1 (weak_low low weak)
  obtain ⟨u,top⟩ := read_at (by omega : 2 ≤ d) (tri_mono (Nat.le_succ _)) small cut
  obtain ⟨v,bottom⟩ := read_at (by omega : 2 ≤ d+1) le_rfl
    (by rw [pow_succ];omega : tri (d+1) < 2^(d+1)) cut
  exact ⟨cut,u,v,top,bottom⟩

/-- A three on the parent and a zero on the left already give the
    necessary order tests. No forecast of other split losses is used. -/
theorem tests (old : 4 ≤ d) (lo : a < 2^d) (large : 16 ≤ k)
    (top : symbol k a d=3) (left : symbol k a (d+1)=0) :
    ∃ C γ, Tests a k C d γ ∧ Exact (moment a k 3) γ ∧
      Readout k a d (tri (d+1)) (3*d+γ) := by
  obtain ⟨low,u,v,first,next⟩ := turn_data old lo left
  have le := (le_min_iff.mp low).1
  obtain ⟨h,s,eq,main,_,_,z,atP⟩ := first.exact
  obtain ⟨h',s',eq',below,_,_,z',atQ⟩ := next.exact
  rw [top] at main
  rw [left] at below
  have const := weight le
  have aprice := const.le z.paid
  have exactC := (z'.top (coeff_top below)).unique const
  have third := exact_unscale ((atP 3 (by decide) le_rfl).top (coeff_top main))
  have above (j : ℕ) (pos : 0 < j) (hi : j ≤ 3) :=
    unscale ((atQ j pos hi).next.mp (coeff_above below pos))
  have high := third.le (above 3 (by decide) le_rfl)
  have lin := above 1 (by decide) (by decide)
  have quad := unscale (atP 2 (by decide) (by decide)).paid
  have lq := above 2 (by decide) (by decide)
  refine ⟨_,_,⟨le,large,by omega,rfl,by omega,by omega,lin.of_le (by omega),
    quad.of_le (by omega),lq.of_le (by omega)⟩,third,?_⟩
  convert first using 1
  omega

end Stripes.Moments
