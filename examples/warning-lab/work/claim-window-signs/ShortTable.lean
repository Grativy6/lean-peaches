import SecondDigit
noncomputable section
namespace Window.Signs
open Window.K Window.Warning Window.Inside Finset

variable {n k d c j N p a b i y t h r m : ℕ}

def target (p c u : ℕ) :=
  (along (c*u%(p^2)) 16).2 % (p^2) = (2:ℕ)^p%(p^2)

def Survives (p c : ℕ) := ∃ u : ℕ, u∣2^p-1 ∧ target p c u

theorem row_square (hp : p.Prime) (hi : 16<p) (n : ℕ) :
    ways n 16 ≡ ways (n%(p^2)) 16 [MOD p^2] := by
  have hd : p^2∣n-n%(p^2) :=
    (Nat.modEq_iff_dvd' (Nat.mod_le ..)).mp (Nat.mod_modEq ..)
  have v := (all_rows 16 (n%(p^2)) (n-n%(p^2))).of_dvd hd
  rw [Nat.add_sub_of_le (Nat.mod_le ..),constants.1] at v
  have u := (not_small hp hi).of_dvd_right (dvd_pow_self 720720 (by decide : 64≠0))
  exact Nat.ModEq.cancel_left_of_coprime (u.pow_left 2).gcd_eq_one v

theorem source (hp : p.Prime) (hi : 16<p)
    (s : Window.Inside.Split n 16 (p^(a+1)) c d) (eq : ways n 16=2^(p^(a+1))) :
    Survives p c := by
  obtain ⟨x,dv,f⟩ := s.low
  obtain ⟨u,h,g⟩ := cut hp dv
  refine ⟨u,h,?_⟩
  have y : c*u%(p^2)=n%(p^2) := (show c*u ≡ n [MOD p^2] from
    (g.symm.mul_left c).trans (by rw [f]))
  rw [target,along_exact,y]
  exact (row_square hp hi n).symm.trans ((show ways n 16 ≡ 2^(p^(a+1)) [MOD p^2] by
    rw [eq]).trans (power_step hp a))

theorem simple (h : Nat.Prime (2^p-1))
    (l : ¬target p c 1) (r : ¬target p c (2^p-1)) : ¬Survives p c := by
  rintro ⟨u,d,t⟩
  rcases (Nat.dvd_prime h).mp d with rfl|rfl
  · exact l t
  exact r t

end Window.Signs
