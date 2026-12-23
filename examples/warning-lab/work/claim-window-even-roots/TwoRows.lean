import ToCount

namespace Window.EvenRoot
open Window.K Window.Warning Window.Turn

-- A short infinite descent. Including the zero case in the conclusion
-- makes the nonzero assumption in the application visible.
theorem only_zero (a b : ℕ) (e : a^2=2*b^2) : b=0 := by
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    by_contra ne
    have a2 := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ a^2 from ⟨_,e⟩)
    obtain ⟨i,rfl⟩ := a2
    have u : b^2=2*i^2 := by nlinarith
    obtain ⟨j,rfl⟩ := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ b^2 from ⟨_,u⟩)
    have v : i^2=2*j^2 := by nlinarith
    have := ih j (by omega) i v
    omega

theorem no_ratio {a b : ℤ} (pos : 0<b^2) (e : a^2=2*b^2) : False := by
  have eq := congrArg Int.natAbs e
  rw [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_pow] at eq
  have zero := Int.natAbs_eq_zero.mp (only_zero _ _ eq)
  rw [zero] at pos
  contradiction

theorem first_two {k : ℕ} (hk : 0<k) :
    poly k (shift k 0)=Window.Turn.norm k ∧
    poly k (shift k 1)=2*Window.Turn.norm k := by
  rw [at_center,at_center,saturated 0 k (Nat.zero_le _),saturated 1 k hk]
  push_cast
  exact ⟨by ring,by ring⟩

theorem not_a_square {k : ℕ} (hk : 0<k) {D : ℤ} (pd : 0<D) (H : ℤ → ℤ) :
    ¬(∀ n, D^2*poly k (shift k n)=(H (shift k n))^2) := by
  intro all
  have a := all 0
  have b := all 1
  rw [(first_two hk).1] at a
  rw [(first_two hk).2] at b
  apply no_ratio (a:=H (shift k 1)) (b:=H (shift k 0))
  · rw [←a]
    exact mul_pos (pow_pos pd _) (norm_pos k)
  · rw [←a,←b]
    ring

end Window.EvenRoot
