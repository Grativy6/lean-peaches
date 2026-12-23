import OddEcho
namespace Window.Periods
open Window.K Window.Warning

theorem starts (m k : ℕ) :
    period m 0=1 ∧ period 1 k=1 ∧ (0<k → period 0 k=0) := by
  simp [period,surcharge]
  omega

theorem at_42 : period 42 17=42336 ∧ Nat.lcmUpto 17*42=514594080 ∧
    period 17 17=289 ∧ period 67 18=67 := by decide +kernel

theorem always_42 (s D : ℕ) :
    Tail 42 17 D s ↔ 42336∣D := by rw [exact_tail,at_42.1]

theorem no_shorter (s : ℕ) : IsLeast {D | 0<D ∧ Tail 42 17 D s} 42336 := by
  rw [←at_42.1]
  exact least (by decide) _ _

theorem first_at_17 : EqualThrough 2 17 1 2 16 ∧
    ways (1+16) 17 % 2=0 ∧ ways (2+16) 17 % 2=1 := by
  have go (x : ℕ) : ways x 17=(along x 17).2 := by rw [along_exact]
  refine ⟨(too_short (by decide)).1,?_⟩
  rw [go,go]
  decide +kernel

theorem four_needed (s : ℕ) :
    (∀ n, Extra n 3 → shared s 3 (n+1)∣4) ∧
    ¬(∀ n, Extra n 3 → shared s 3 (n+1)∣2) := by
  refine ⟨fun _ h => odd_guard (by decide) (by decide) h s,?_⟩
  intro all
  have v := all _ twenty_three.1
  rw [twenty_three.2 s] at v
  exact absurd v (by decide)

end Window.Periods
