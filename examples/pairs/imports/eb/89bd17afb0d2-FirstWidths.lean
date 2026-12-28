import SplitGap
import HalfMoment

noncomputable section
namespace SideBySide
open Stripes Stripes.Center Stripes.Moments Stripes.SquareTest Stripes.Slide Stripes.Expansion
open Window.Roots Finset
open scoped Classical

variable {m q r t b : ℕ}

def both (m t : ℕ) :=
   WordCount.complete (row 0 m t) ∧ WordCount.complete (row 1 m t)

theorem exact (m t : ℕ) : both m t ↔ Full m t := by
  simp only [both,WordCount.complete_iff,Full,row,zero_add,add_comm 1 (2^m*t)]

theorem cover (late : 28≤m) (lo : 2≤q) (hi : q≤m.log2)
    (fit : t≤extent m q) (bound : t≤2^(2^q)) : both m t := by
  have side (b : ℕ) (small : b≤1) : WordCount.complete (row b m t) := by
    rw [WordCount.complete_iff]
    by_contra bad
    obtain ⟨a,i,z,u,h,start⟩ := witness late small lo hi fit bad
    have up := h.inside.trans_lt h.away
    have low : q ≤ i.log2 := (Nat.le_log2 (by have := h.new;omega)).mpr start
    have high := (h.distance (lo.trans low) (Nat.log2_self_le (by have := h.new;omega))
      Nat.lt_log2_self).1
    have eq : 2^(m+2^i.log2) ∣ a-i := by
      have lift : High (((a-i:ℕ):ℤ):ℚ) (↑(m+2^i.log2:ℕ)) := by
        rw [Nat.cast_sub up.le]
        push_cast
        exact high
      exact_mod_cast high_int.mp lift
    have wide := Nat.le_of_dvd (by omega : 0<a-i) eq
    have above := h.top
    have := h.new
    unfold row at above
    have le := Nat.mul_le_mul_left (2^m) (bound.trans
      (Nat.pow_le_pow_right (by decide : 0<2) (Nat.pow_le_pow_right (by decide) low)))
    rw [pow_add] at wide
    omega
  exact ⟨side 0 (by decide),side 1 (by decide)⟩

theorem early_band (late : 28≤m) (near : m<2^m.log2+m.log2) (fit : t≤extent m m.log2) :
    both m t := by
  have wide := covers late
  exact cover late (by omega) le_rfl fit
    (fit.trans (Nat.pow_le_pow_right (by decide) (by omega : m-m.log2+1≤2^m.log2)))

def countLe (m q w : ℕ) :=
  ∀ xs : List ℕ, xs.Nodup →
    (∀ t∈xs, 1≤t ∧ t≤extent m q ∧ ¬both m t) → xs.length≤w

theorem from_count (late : 28≤m) : countLe m m.log2 (2^(m.log2+1)) := by
  intro xs nd h
  rw [←List.toFinset_card_of_nodup nd]
  apply le_trans _ (all_second late)
  apply Finset.card_le_card
  intro t mem
  obtain ⟨a,b,c⟩ := h _ (List.mem_toFinset.mp mem)
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨a,b⟩,fun x => c ((exact m t).mpr x)⟩

/- This is the necessary condition used by the two half-range calculations.
   It is a distinct Lean target from the two-language price statements. -/
theorem survey (late : 28≤m) (small : b≤1) (fit : t≤2^(m-1))
    (loss : ¬WordCount.complete (row b m t)) :
    ∃ a i w u : ℕ, 4 ≤ i ∧ i < 2^(m.log2+1) ∧
      0 < w ∧ w < 2^(i.log2-1) ∧ 0 < u ∧
      t=2^(m-i.log2)*w+u ∧ 2^i*u < (1+b*i)*t ∧
      lastIndex m.log2 < a ∧ a ≤ row b m t ∧ (1+b*i)*(a-i)=2^(m+i)*u ∧
      High (priceAt m.log2 i.log2 b i*(u:ℚ)^2-w) (↑(m-i.log2:ℕ)) ∧
      Higher (row b m t) m a :=
  half_test late small fit (fun h => loss ((WordCount.complete_iff _).mpr h))

end SideBySide
