import ChoiceLimits

/- Permission to run this fixed ten-movement plan is separate from
   whether the energy budget can pay for it. Silence stays distinct
   from a refusal. All replies are supplied as data. -/
noncomputable section
namespace Voices
open Personal ChoiceLimits Basket Ten Support

inductive Reply where
  | pending
  | refuse
  | allow (bound : ℝ)

def ready (r : ℕ → Reply) := ∀ i, live i → ∃ b, r i = .allow b
def limitOf : Reply → ℝ
  | .allow b => b
  | _ => 0

def bounds (r : ℕ → Reply) (i : ℕ) := limitOf (r i)

def respectsAll (v : ℕ → ℝ) (r : ℕ → Reply) :=
  ∀ i, live i → ∃ b, r i = .allow b ∧ v i ≤ b

def mayRead (r : ℕ → Reply) (Y : ℝ) :=
  ∃ v, reads v ∧ respectsAll v r ∧ covers v Y

theorem replies_iff (v : ℕ → ℝ) (r : ℕ → Reply) :
    respectsAll v r ↔ ready r ∧ honors v (bounds r) := by
  constructor
  · intro h
    constructor
    · intro i k
      obtain ⟨b,w,_⟩ := h i k
      exact ⟨b,w⟩
    · intro i k
      obtain ⟨b,w,s⟩ := h i k
      simpa [bounds,w,limitOf] using s
  · rintro ⟨given,use⟩ i k
    obtain ⟨b,w⟩ := given i k
    exact ⟨b,w,by simpa [bounds,w,limitOf] using use i k⟩

theorem permission_and_price (r : ℕ → Reply) (Y : ℝ) :
    mayRead r Y ↔ ready r ∧ ∃ ok : fits (bounds r), value (bounds r) ok ≤ Y := by
  rw [← ChoiceLimits.exact_iff]
  constructor
  · rintro ⟨v,p,l,w⟩
    obtain ⟨given,h⟩ := (replies_iff v r).mp l
    exact ⟨given,v,p,h,w⟩
  · rintro ⟨g,v,p,l,w⟩
    exact ⟨v,p,(replies_iff v r).mpr ⟨g,l⟩,w⟩

theorem stop {r : ℕ → Reply} {i : ℕ} (k : live i)
    (h : r i = .refuse ∨ r i = .pending) (Y : ℝ) : ¬ mayRead r Y := by
  intro u
  obtain ⟨b,w⟩ := ((permission_and_price r Y).mp u).1 i k
  rcases h with q|q <;> rw [q] at w <;> cases w

theorem zero_limit {r : ℕ → Reply} {i : ℕ} (k : live i) (h : r i = .allow 0)
    (Y : ℝ) : ¬ mayRead r Y := by
  rw [permission_and_price,← ChoiceLimits.exact_iff]
  exact fun g => zero_blocks (h:=bounds r) k (by simp [bounds,h,limitOf]) Y g.2

theorem either_late {r : ℕ → Reply}
    (h : r 14 = .refuse ∨ r 15 = .refuse) (Y : ℝ) : ¬ mayRead r Y := by
  rcases h with l|k
  · exact stop (i:=14) (by unfold live;decide) (Or.inl l) Y
  · exact stop (i:=15) (by unfold live;decide) (Or.inl k) Y

theorem all_answered (h : ℕ → ℝ) (Y : ℝ) :
    mayRead (fun i => .allow (h i)) Y ↔ possible h Y := by
  rw [permission_and_price,← ChoiceLimits.exact_iff]
  have p : ready (fun i => .allow (h i)) := fun i _ => ⟨_,rfl⟩
  rw [and_iff_right p]
  rfl

end Voices
