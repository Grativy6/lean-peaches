import ThreeAnswers
noncomputable section
namespace Window.Spill
open Window.Addresses Window.K Window.Warning Window.Census Window.Cover Finset

theorem each_limit (k : ℕ) (h : seven k) : ∃ f : ℕ → Bool, adequate k f := by
  rcases h with rfl|other
  · let f (b : ℕ) : Fin 2 := ⟨b%2,by omega⟩
    obtain ⟨read,ok⟩ := locate (f:=f) (p:=2) rows11 (by decide +kernel) (fun _ => rfl)
    refine ⟨fun b => decide (b%2=1),fun n bit j =>
        read n (if bit then 1 else 0) j,?_⟩
    intro b j
    dsimp only
    have same : (if decide (b%2=1) then (1 : Fin 2) else 0)=f b := by
      split <;> apply Fin.ext <;> simp_all [f]
    rw [same,ok]
  exact ⟨question,one_bit k other⟩

theorem no_uniform_bit :
    ¬ ∃ f : ℕ → Bool, ∀ k, seven k → adequate k f := by
  rintro ⟨f,h⟩
  have ok : sufficient 2 := by
    refine ⟨fun b => if f b then 1 else 0,?_⟩
    intro k hk
    obtain ⟨read,R⟩ := h k hk
    refine ⟨fun n (bit : Fin 2) j => read n (decide (bit=1)) j,?_⟩
    intro b j
    have r := R b j
    cases e : f b <;> simpa [e] using r
  exact (by decide : ¬3≤2) (at_least_three ok)

theorem all_limits_obstruction :
    ¬ ∃ f : ℕ → Bool, ∀ k, adequate k f := by
  rintro ⟨f,h⟩
  exact no_uniform_bit ⟨f,fun k _ => h k⟩

end Window.Spill
