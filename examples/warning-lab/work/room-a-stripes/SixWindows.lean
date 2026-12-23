import SmallReadings

noncomputable section
namespace Stripes.Lifted
open Center Density Frequency Finset Run Seeds Reentry Moments Window.Settling

variable {A a n b x y k l z e m q i j r u t C D W : ℕ} {β : ℤ}

def start (a r : ℕ) :=
  if a=138 then (if r=0 then 518222 else 6203)
  else if a=394 then (if r=0 then 122318 else 402363)
  else (if r=0 then 234062 else 290875)

def rate (a r : ℕ) : ℤ :=
  if r=0 then (if a=138 then 2 else -1) else -2

theorem Prefix.info (p : Prefix A a n) (bit : r < 2) :
    a ≤ start a r ∧ start a r < 2^19 ∧ start a r%2=r ∧
      -2 ≤ rate a r ∧ rate a r ≤ 2 := by
  rcases p.base with rfl|rfl|rfl <;> interval_cases r <;> decide

theorem Prefix.both (p : Prefix A a n) (bit : r < 2) :
    High (moment A (start a r) 1) 17 ∧ ∀ k, k%2^19=start a r →
      Exact (moment A k 2) (rate a r) := by
  have small := (p.info bit).2.1
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := costs
  rcases p.base with rfl|rfl|rfl <;> interval_cases r
  · exact p.readings small h₁ (by decide)
  · exact p.readings small h₂ (by decide)
  · exact p.readings small h₃ (by decide)
  · exact p.readings small h₄ (by decide)
  · exact p.readings small h₅ (by decide)
  exact p.readings small h₆ (by decide)

theorem Prefix.test (p : Prefix A a n) (k : ℕ) :
    High (moment A k 1) 17 ↔ k%2^19=start a (k%2) := by
  have bit := Nat.mod_lt k (by decide : 0 < 2)
  have info := p.info bit
  have high := (p.both bit).1
  have test := p.dominant.precision info.2.2.1.symm (by decide : 1 ≤ 19)
  rw [Nat.mod_eq_of_lt info.2.1] at test
  exact ⟨fun h => test.mp (high.sub h),fun h => by simpa using high.sub (test.mpr h)⟩

theorem Prefix.input (p : Prefix A a n) (bit : r < 2)
    (done : ∀ k q, 14 ≤ q → A < 2^q → symbol k A q ≤ 2) :
    WindowData A (start a r) (rate a r) := by
  obtain ⟨le,short,_,low,high⟩ := p.info bit
  obtain ⟨lin,more⟩ := p.both bit
  have limits := p.limits
  refine ⟨p.dominant,by omega,?_,short,?_,low,high,lin,more,fun k q _ => done k q⟩
  · obtain ⟨z,_,form⟩ := p.form
    have := p.base
    omega
  rcases eq_or_lt_of_le p.old with eq|lt
  · left;rw [p.eq,← eq];simpa [headAt] using le
  right
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) lt
  exact Nat.le_log_of_pow_le (by decide) (by omega)

end Stripes.Lifted
