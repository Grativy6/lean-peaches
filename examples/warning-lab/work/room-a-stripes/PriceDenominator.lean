import CommonMultiple
import PriceSize

namespace Stripes.Binary
open SquareTest Finset

variable {d n i : ℕ}

def Whole (x : ℚ) : Prop := ∃ z : ℤ, x=z

theorem whole_sum {f : ℕ → ℚ} (step : ∀ j < n, Whole (f j)) :
    Whole (∑ j ∈ range n, f j) := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih (fun j h => step j (by omega))
    obtain ⟨y,hy⟩ := step n (by omega)
    exact ⟨x+y,by rw [sum_range_succ,hx,hy,Int.cast_add]⟩

theorem paid (div : n ∣ d) (live : 0 < n) (a : ℕ) :
    Whole (d*((a:ℚ)/n)) := by
  obtain ⟨x,rfl⟩ := div
  refine ⟨↑(x*a:ℕ),?_⟩
  push_cast
  field_simp

theorem both_sums (ok : Common i d) :
    Whole (d*harmonic (i-1)) ∧ Whole (d*part i) := by
  rw [harmonic,part,V,mul_sum,mul_sum]
  constructor
  · apply whole_sum
    intro j low
    simpa using paid (ok.2 (j+1) (by omega) (by omega)) (by omega) 1
  apply whole_sum
  intro j low
  simpa only [Nat.cast_sub (by omega : j+1 ≤ i),Nat.cast_pow,Nat.cast_ofNat] using
    paid (ok.2 (i-(j+1)) (by omega) (by omega)) (by omega) (2^(j+1))

theorem paid_price (ok : Common i d) (b : ℕ) :
    Whole ((↑(d*(i+1)^2:ℕ):ℚ)*shortPrice b i) := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := both_sums ok
  rw [shortPrice]
  split
  · refine ⟨((i:ℤ)+1)^2*(x-y),?_⟩
    push_cast
    rw [← hx,← hy,evenPart]
    ring
  refine ⟨((i:ℤ)+1)^2*(x-d)-((i:ℤ)+1)*(y-d)+d*2^i,?_⟩
  push_cast
  rw [← hx,← hy,oddPart]
  field_simp

theorem denominator (big : 16 ≤ i) (b : ℕ) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 2^(3*i-5) ∧ Whole (d*shortPrice b i) := by
  obtain ⟨d,ok,cap⟩ := common_bound i
  refine ⟨_,Nat.mul_pos ok.1 (by positivity),?_,paid_price ok b⟩
  have low := exponential big
  rw [show i-1=2+(i-3) by omega,pow_add] at low
  convert Nat.mul_le_mul cap (by omega : (i+1)^2 ≤ 2^(i-3)) using 1
  rw [← pow_add,show 2*i-2+(i-3)=3*i-5 by omega]

end Stripes.Binary
