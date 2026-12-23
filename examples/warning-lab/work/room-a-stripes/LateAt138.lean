import TwoReturns

noncomputable section
namespace Stripes.Reentry
open Center Density Frequency Moments Finset Run Seeds Stripes.Continue Deep Window.Settling

variable {A a n p d m N k l b e y j t u q D B W : ℕ}

def lateTest (k q : ℕ) : Prop :=
  (q=70 ∧ k%2^74=evenX ∧ k%2^76≠evenX) ∨
  (q=72 ∧ k%2^72=1745151667409802762299 ∧ k%2^74≠oddX)
open scoped Classical

/-- A seed is possible only at the displayed two depths. These are
    equivalences on the whole input, with no finite search bound. -/
theorem seeds138 (k q : ℕ) :
    Seed k 138 q ↔
      (q=70 ∧ k%2^74=evenX) ∨ (q=72 ∧ k%2^72=1745151667409802762299) := by
  by_cases even : k%2=0
  · rw [even_anchor.seed (by unfold evenX;omega : k%2=evenX%2),
      show evenX%2^74=evenX by decide,or_iff_left (by omega)]
  rw [odd_anchor.seed (by unfold oddX;omega : k%2=oddX%2),
    show oddX%2^72=1745151667409802762299 by decide,
    or_iff_right (by unfold evenX;omega)]

theorem late_loss (k : ℕ) (high : 14 ≤ q) :
    loss (cleared k) 138 q=if lateTest k q then 2 else 0 := by
  have lo : 138 < 2^q := (show 138 < (2:ℕ)^14 by decide).trans_le
    (Nat.pow_le_pow_right (by decide) high)
  by_cases even : k%2=0
  · rw [even_anchor.law (by unfold evenX;omega : k%2=evenX%2) lo (cap138 k high),
      show evenX%2^74=evenX by decide,show evenX%2^76=evenX by decide,
      lateTest,or_iff_left (by omega)]
    simp
  rw [odd_anchor.law (by unfold oddX;omega : k%2=oddX%2) lo (cap138 k high),
    show oddX%2^72=1745151667409802762299 by decide,show oddX%2^74=oddX by decide,
    lateTest,or_iff_right (by unfold evenX;omega)]
  simp

theorem send_again (k : ℕ) (high : 14 ≤ q) :
    symbol k (138+2^q) (q+1)=3 ↔
      (q=70 ∧ k%2^76=evenX) ∨ (q=72 ∧ k%2^74=oddX) := by
  constructor
  · intro hit
    have lo : 138 < 2^q := (show 138 < (2:ℕ)^14 by decide).trans_le
      (Nat.pow_le_pow_right (by decide) high)
    have bill := Flow.balance k lo
    have bound := cap138 k high
    have seed : Seed k 138 q := ⟨lo,by omega,by omega⟩
    rcases (seeds138 k q).mp seed with ⟨rfl,h⟩|⟨rfl,h⟩
    · have digits := even_anchor.digits (k:=k) (h.trans (by decide : evenX=evenX%2^74))
      exact Or.inl ⟨rfl,(digits.1.mp hit).trans (by decide)⟩
    have digits := odd_anchor.digits (k:=k) (h.trans (by decide : 1745151667409802762299=oddX%2^72))
    exact Or.inr ⟨rfl,(digits.1.mp hit).trans (by decide)⟩
  rintro (⟨rfl,h⟩|⟨rfl,h⟩)
  · have exactWord := h.trans (by decide : evenX=evenX%2^76)
    exact (even_anchor.digits (trim (by decide : 74 ≤ 76) exactWord)).1.mpr exactWord
  have exactWord := h.trans (by decide : oddX=oddX%2^74)
  exact (odd_anchor.digits (trim (by decide : 72 ≤ 74) exactWord)).1.mpr exactWord

theorem odd_separation (low : k%2^11=59) (t : ℕ) :
    watch k 10 7 1 1 (2+t)=.divided := by
  have first := odd_stop.1
  have r := early_budget (by decide : 3 ≤ 7)
  have band := first.band (r.earlier (by decide))
  have same : k%2^(widthAt 7 3)=59%2^(widthAt 7 3) := low
  have live := band k (trim (by decide : widthAt 7 2 ≤ widthAt 7 3) same)
  have next : indexAt k 10 7 3 1=2 := (congrArg Prod.fst (band.pair r same)).trans odd_stop.2
  have step := (left_alive live (by decide) (r.earlier (by decide))).2
  rw [show 2+t=t+1+1 by omega,watch]
  simp only [step,ite_true]
  rw [watch]
  simp [pairAt,next]

/-- A specific class beyond the depth-71 census. Its preceding path
    is already divided. The later charge adds a disjoint class. -/
theorem new_odd (low : k%2^74=1745151667409802762299) :
    k%128=59 ∧ (∀ t, watch k 10 7 1 1 (2+t)=.divided) ∧
      loss (cleared k) 138 72=2 ∧ (Window.Roots.places k).card+2 ≤ k := by
  have hit : loss (cleared k) 138 72=2 := by
    rw [late_loss k (by decide),ite_eq_left (by unfold lateTest oddX;omega)]
  exact ⟨by omega,odd_separation (by omega),hit,Run.local_cost (by decide : 138 < 2^72) hit⟩

end Stripes.Reentry
