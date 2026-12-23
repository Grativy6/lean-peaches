import DisjointReturns

noncomputable section
namespace Stripes.Lifted
open Center Density Frequency Finset Run Seeds Reentry Moments Window.Settling

variable {A a n b x y k l z e m q i j r u t C D W : ℕ} {β : ℤ}

open Stripes.Continue Deep

/-- Verify each pair of child indices with the same short arithmetic
    used in the original census. -/
theorem children (x m y : ℕ) (l r : Note) (low : k%2^13=x)
    (bound : addr 10 7 y < 2^(7+m))
    (check : l.valid x (addr 10 7 y) (7+m+1) ∧
      r.valid x (addr 10 7 y+2^(7+m)) (7+m+1)) :
    pairAt k 10 7 m y=(l.deg+1,r.deg+1) := by
  have left := Note.sound check.1 (by rw [pow_succ];omega) low
  have right := Note.sound check.2 (by rw [pow_succ];omega) low
  rw [pairAt,indexAt,indexAt,Deep.plus,← Nat.add_assoc,left,right]

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem through394 (low : k%2^13=7630) (t : ℕ) :
    watch k 10 7 1 1 (3+t)=.divided := by
  have a : pairAt k 10 7 1 1=(1,3) :=
    children _ _ _ ⟨14,23,0⟩ ⟨16,26,2⟩ low (by decide) (by decide +kernel)
  have b : pairAt k 10 7 2 3=(3,1) :=
    children _ _ _ ⟨19,31,2⟩ ⟨17,26,0⟩ low (by decide) (by decide +kernel)
  have c : pairAt k 10 7 3 3=(2,2) :=
    children _ _ _ ⟨21,33,1⟩ ⟨21,33,1⟩ low (by decide) (by decide +kernel)
  rw [show 3+t=t+1+1+1 by omega]
  norm_num [watch,a,b,c]

theorem short394 (low : k%2^13=955) (t : ℕ) :
    watch k 10 7 1 1 (2+t)=.divided := by
  have a : pairAt k 10 7 1 1=(1,3) :=
    children _ _ _ ⟨14,23,0⟩ ⟨16,26,2⟩ low (by decide) (by decide +kernel)
  have b : pairAt k 10 7 2 3=(2,2) :=
    children _ _ _ ⟨18,30,1⟩ ⟨18,30,1⟩ low (by decide) (by decide +kernel)
  rw [show 2+t=t+1+1 by omega]
  norm_num [watch,a,b]

theorem through650 (low : k%2^13=4686) (t : ℕ) :
    watch k 10 7 1 1 (3+t)=.divided := by
  have a : pairAt k 10 7 1 1=(3,1) :=
    children _ _ _ ⟨16,26,2⟩ ⟨14,23,0⟩ low (by decide) (by decide +kernel)
  have b : pairAt k 10 7 2 1=(1,3) :=
    children _ _ _ ⟨17,26,0⟩ ⟨19,31,2⟩ low (by decide) (by decide +kernel)
  have c : pairAt k 10 7 3 5=(2,2) :=
    children _ _ _ ⟨21,33,1⟩ ⟨21,33,1⟩ low (by decide) (by decide +kernel)
  rw [show 3+t=t+1+1+1 by omega]
  norm_num [watch,a,b,c]

theorem divided (base : a=138 ∨ a=394 ∨ a=650) (bit : r < 2)
    (rem : k%2^19=start a r) (t : ℕ) : watch k 10 7 1 1 (6+t)=.divided := by
  rcases base with rfl|rfl|rfl <;> interval_cases r <;> norm_num [start] at rem
  · obtain ⟨b,eq⟩ := stops_early rem
    rw [show 6+t=6-1+(t+1) by omega,along_left b (early_budget (by decide)),watch]
    simp [eq]
  · rw [show 6+t=2+(4+t) by omega]
    exact odd_separation (by omega) _
  · rw [show 6+t=3+(3+t) by omega]
    exact through394 (by omega) _
  · rw [show 6+t=2+(4+t) by omega]
    exact short394 (by omega) _
  · rw [show 6+t=3+(3+t) by omega]
    exact through650 (by omega) _
  rw [show 6+t=2+(4+t) by omega]
  exact odd_separation (by omega) _

/-- Every family member in either parity supplies an entire
    progression with a genuine later loss after the first division. -/
theorem later_progression (p : Prefix A a n) (bit : r < 2) :
    ∃ D W y, n < D ∧ 19 ≤ W ∧ y < 2^W ∧ ∀ k, k%2^W=y →
      k%2^19=start a r ∧ Transfer k 10 4 3 7 ∧
      (∀ t, watch k 10 7 1 1 (6+t)=.divided) ∧
      loss (cleared k) A D=2 ∧ (Window.Roots.places k).card+2 ≤ k := by
  obtain ⟨_,d,w,_,row⟩ := (p.window bit).classify
  obtain ⟨u,cap,word,good⟩ := row.progression
  have order := row.toChoice.prices
  have := p.extra
  have := row.toChoice.large
  have := p.info bit
  have early : 19 ≤ w+1 := by omega
  refine ⟨d,w+1,u,by omega,early,cap,fun k h => ?_⟩
  have rem : k%2^19=start a r := by
    rw [← Nat.mod_mod_of_dvd k (pow_dvd_pow 2 early),h,word]
  refine ⟨rem,ten.mpr ?_,divided p.base bit rem,good k h⟩
  rcases p.base with rfl|rfl|rfl <;> interval_cases r <;> norm_num [start] at rem <;> omega

end Stripes.Lifted
