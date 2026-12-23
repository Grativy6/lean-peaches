import Consecutive
namespace Window.Scale
open Window.Turn Window.EvenRoot

def Test (m t : ℕ) :=
  (List.range (m+1)).all fun i => decide ((2:ℤ)^(t+1) ∣ row m i-2^t)

def Uniform (m t : ℕ) := ∀ n, ∃ u : ℤ, row m n=2^t*(2*u+1)

theorem test_iff (m t : ℕ) : Test m t=true ↔ Uniform m t := by
  have g : Test m t=true ↔ ∀ i≤m, (2:ℤ)^(t+1) ∣ row m i-2^t := by
    simp [Test,List.all_eq_true,List.mem_range]
  rw [g,←row_iff]
  constructor
  · intro h n
    obtain ⟨u,hu⟩ := h n
    rw [pow_succ] at hu
    exact ⟨u,by linear_combination hu⟩
  · intro h n
    obtain ⟨u,hu⟩ := h n
    exact ⟨u,by rw [pow_succ,hu];ring⟩

theorem exact_grid {m t : ℕ} (h : Uniform m t) (n : ℕ) :
    (2:ℤ)^t ∣ row m n ∧ ¬(2:ℤ)^(t+1) ∣ row m n := by
  obtain ⟨v,hv⟩ := h n
  rw [hv,pow_succ]
  refine ⟨dvd_mul_right _ _,?_⟩
  rintro ⟨x,e⟩
  rw [mul_assoc] at e
  have := mul_left_cancel₀ (by positivity : (2:ℤ)^t≠0) e
  omega

theorem uniform_odd {m : ℕ} (odd : m%2=1) : Uniform m (free m) := by
  intro n
  obtain ⟨a,h⟩ := kept (m:=m) (shift (2*m) n)
  have bad := tight odd (grid_odd m n)
  have oddA : Odd a := by
    rw [←Int.not_even_iff_odd]
    rintro ⟨u,eu⟩
    exact bad ⟨u,by rw [h,pow_succ,eu];ring⟩
  obtain ⟨u,hu⟩ := oddA
  exact ⟨u,by unfold row;rw [h,hu]⟩

set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
theorem row18 : Uniform 9 11 := by
  have f := uniform_odd (by decide : 9%2=1)
  rw [show free 9=11 by decide +kernel] at f
  exact f

theorem row20 : Uniform 10 27 := (test_iff _ _).mp (by decide +kernel)
theorem row16 : Uniform 8 30 := (test_iff _ _).mp (by decide +kernel)

end Window.Scale
