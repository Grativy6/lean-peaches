import SmallIntercept
import NegativeExclusion

noncomputable section
namespace Stripes.Slide
open Finset Polynomial Center Density

/-- Integer parameters for one scale. H is the requested order of
    the short sum. z is the number of bits available for extrapolation
    after removing the denominator costs. -/
structure Budget (b m l R J H e z n : ℕ) : Prop where
  start : b ≤ J
  narrow : J+1 < 2^e
  tail : H+R ≤ J+1
  deep : e+z ≤ m
  positive : 0 < z
  tests : 1 < n
  samples : z*n+n*l ≤ H
  room : b*(R+l+5)+1+3*e ≤ z*n
  old : slopeOrder b < ((e+z:ℕ):ℤ)-3*e
  last : slopeOrder b < (H:ℤ)-R

def row (b m t : ℕ) := b+2^m*t

structure Reading (b m R J H a t : ℕ) : Prop where
  above : J < a
  inside : a ≤ row b m t
  top : row b m t < 2^R
  hit : High (shortMoment (row b m t) a J) H

variable {b m l R J H e z n i u v : ℕ} {q r c A B : ℤ} {s : Finset ℕ} {f : ℕ → ℕ}

theorem off_minus_one (budget : Budget b m l R J H e z n)
    (g : Reading b m R J H (f i) i) (hi : i ∈ s)
    (line : Line s f R l (e+z) q r c) (bad : c = -q) (odd : Odd b) : False := by
  have near : (2:ℤ)^(e+z) ∣ q*((f i:ℤ)+1) := by
    rw [mul_add,mul_one,line.on_line _ hi,bad,show -q+r*i+q=r*i by ring]
    exact dvd_mul_of_dvd_left line.steep _
  have paid : 2^(e+z) ∣ f i + 1 := by
    exact_mod_cast (OrderTwo.unit line.odd).cancel_lower (by simpa using near :
      (2:ℤ)^(0+(e+z)) ∣ q*((f i:ℤ)+1))
  have add : 2^(e+z) ∣ 2^m*i := dvd_mul_of_dvd_left (pow_dvd_pow _ budget.deep) _
  have even : 2 ∣ 2^m*i := dvd_trans (dvd_pow_self _ (by have := budget.positive;omega)) add
  have parity : Odd (row b m i) := by
    rw [Nat.odd_iff,row]
    rw [Nat.odd_iff] at odd
    omega
  exact negative_exclusion budget.start g.above g.inside parity g.top budget.tail budget.narrow
    (Nat.le_add_right _ _) budget.old budget.last (by simpa [row] using add) paid g.hit

theorem line_limit (budget : Budget b m l R J H e z n)
    (small : ∀ t ∈ s, t ≤ 2^l)
    (data : ∀ t ∈ s, Reading b m R J H (f t) t)
    (safe : ∀ t ∈ s, Clear (f t) J e)
    (line : Line s f R l (e+z) q r c) : s.card < n := by
  by_contra! many
  obtain ⟨x,hx⟩ := card_pos.mp (by have := budget.tests;omega : 0 < s.card)
  have g := data x hx
  have ready : Reads J b m H f s :=
    fun t h => to_segment (data _ h).above (data _ h).hit
  have bound := transfer_back (le_trans (Nat.le_add_left _ _) budget.deep)
    many small hx g.above (safe x hx) line ready budget.samples
  have close : (2:ℤ)^(e+1) ∣ c-q*(f x:ℤ) := by
    rw [line.on_line _ hx,← sub_sub,sub_self,zero_sub]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left
      (dvd_trans (pow_dvd_pow _ (by have := budget.positive;omega)) line.steep) _)
  have cleared := remove_tail (D:=b*(R+l+5)+1) budget.start (safe x hx) line.odd close
    bound (by have := budget.room;omega)
  have smallBase := initial_small (budget.start.trans
    (g.above.le.trans (g.inside.trans g.top.le))) line.size line.short
  have zero := small_zero cleared (by rw [pow_succ];have := Nat.two_pow_pos (b*(R+l+5));omega)
  obtain ⟨atNeg,odd⟩ := forced_minus_one line.odd zero
  exact off_minus_one budget g hx line atNeg odd

/-- A group of addresses obeying one first order law accounts for
    strictly fewer than n distinct multipliers. -/
theorem limit (budget : Budget b m l R J H e z n)
    (small : ∀ t ∈ s, t ≤ 2^l)
    (data : ∀ t ∈ s, Reading b m R J H (f t) t)
    (safe : ∀ t ∈ s, Clear (f t) J e)
    (near : ∀ x ∈ s, ∀ y ∈ s, (2:ℤ)^(e+z+l) ∣ (f x:ℤ)-f y)
    (p : Pencil s f A B u) (ord : OrderTwo v A) (room : v+(R+l+2) ≤ u) :
    s.card < n := by
  by_cases two : 1 < s.card
  · have height : ∀ i ∈ s, f i ≤ 2^R :=
      fun _ h => (data _ h).inside.trans (data _ h).top.le
    obtain ⟨_,_,_,line⟩ := recover p small height ord room near two
    exact line_limit budget small data safe line
  have := budget.tests
  omega

end Stripes.Slide
