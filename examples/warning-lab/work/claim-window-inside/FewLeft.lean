import Consecutive
noncomputable section
namespace Window.Inside
open Window.K Window.Warning Finset

variable {n k d c j N p a b i y t h r m : ℕ}

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

theorem adjacent_table (lo : c∣720720) (hi : c+1∣1680) :
    c≤15 ∨ c=20 ∨ c=39 ∨ c=55 ∨ c=104 := by
  have check : ∀ j : Fin 1680, j.val∣720720 → j.val+1∣1680 →
      j.val≤15 ∨ j.val=20 ∨ j.val=39 ∨ j.val=55 ∨ j.val=104 := by decide +kernel
  have small := Nat.le_of_dvd (by decide : 0<1680) hi
  exact check ⟨c,by omega⟩ lo hi

theorem twenty_rows (small : c≤20) (big : 16775000≤b) (eq : ways c 16 ≡ 2 [MOD b]) :
    c=1 := by
  have amount : ways 20 16=1047225 := by
    rw [←show (along 20 16).2=ways 20 16 by rw [along_exact]]
    decide +kernel
  have le := ways_mono_runs 16 _ _ small
  unfold Nat.ModEq at eq
  rw [Nat.mod_eq_of_lt (by omega : ways c 16<b),Nat.mod_eq_of_lt (by omega : 2<b)] at eq
  by_contra ne
  have pos : 0<c := by
    by_contra! z
    rw [show c=0 by omega,ways] at eq;omega
  have t := ways_mono_runs 16 2 c (by omega)
  rw [saturated _ _ (by decide),eq] at t;omega

def bare (d : ℕ) := ∀ j : Fin 1000, 2≤j.val → ¬j.val∣d

theorem break_up (huge : 16775000≤b) (limit : d<16775000*1000) (pos : 0<d)
    (test : bare d) (dv : b∣d) : b=d := by
  obtain ⟨u,rfl⟩ := dv
  have small : u<1000 := by
    by_contra! bad
    exact limit.not_ge (Nat.mul_le_mul huge bad)
  have two : u<2 := by
    by_contra! bad
    exact test ⟨u,small⟩ bad (dvd_mul_left _ _)
  have no : u≠0 := by rintro rfl;rw [mul_zero] at pos;omega
  rw [show u=1 by omega,mul_one]

theorem short_list (hp : b.Prime) (big : 16775000≤b) (lo : c∣720720) (hi : c+1∣1680)
    (e : ways c 16 ≡ 2 [MOD b]) :
    c=1 ∨ (c=39 ∧ b=1218083957) ∨ (c=55 ∧ b=16771074169) := by
  rcases adjacent_table lo hi with s|rfl|rfl|rfl|rfl
  · exact Or.inl (twenty_rows (by omega) big e)
  · exact Or.inl (twenty_rows (by decide) big e)
  · have count39 : ways 39 16=2+76*1218083957 := by
      rw [←show (along 39 16).2=ways 39 16 by rw [along_exact]]
      decide +kernel
    rw [count39,Nat.add_modEq_left_iff] at e
    rcases hp.dvd_mul.mp e with h|h
    · have := Nat.le_of_dvd (by decide : 0<76) h;omega
    exact Or.inr (Or.inl ⟨rfl,break_up big (by decide) (by decide) (by unfold bare;decide +kernel) h⟩)
  · have count55 : ways 55 16=2+2865*16771074169 := by
      rw [←show (along 55 16).2=ways 55 16 by rw [along_exact]]
      decide +kernel
    rw [count55,Nat.add_modEq_left_iff] at e
    rcases hp.dvd_mul.mp e with h|h
    · have := Nat.le_of_dvd (by decide : 0<2865) h;omega
    exact Or.inr (Or.inr ⟨rfl,break_up big (by decide) (by decide) (by unfold bare;decide +kernel) h⟩)
  have count104 : ways 104 16=2+587512*793343*6918389 := by
    rw [←show (along 104 16).2=ways 104 16 by rw [along_exact]]
    decide +kernel
  rw [count104,Nat.add_modEq_left_iff,hp.dvd_mul,hp.dvd_mul] at e
  rcases e with (h|h)|h
  · have := Nat.le_of_dvd (by decide : 0<587512) h;omega
  · have := Nat.le_of_dvd (by decide : 0<793343) h;omega
  have := Nat.le_of_dvd (by decide : 0<6918389) h;omega

end Window.Inside
