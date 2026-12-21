import Registry
import Census

/- Seventeen labels, seventeen requests and sixteen transitions.
   The initial position before the first request is free.
   A separate blank initial label would require a separate address. -/
namespace Orchard
open Meter Capacity Exposure

theorem three_prices (N c : Nat) :
    (∃ D : Device 17 16, fits D (fun _ => c) ∧ sized D N) ↔
      273 ≤ N ∧ 17 ≤ c := by
  rw [joint_uniform (by decide)]
  rfl

theorem solo (a : Fin 17) (c : Nat) :
    (∃ D : Device 17 16, limited D a c) ↔ 9 ≤ c := by
  rw [individual (by decide)]
  omega

theorem popular (g : List (Fin 17)) (nd : g.Nodup) (size : g.length=3) (c : Nat) :
    (∃ D : Device 17 16, Group.served D g c) ↔ 12 ≤ c := by
  rw [Group.exact_group (by decide) 16 c nd (by omega),size]
  rfl

theorem friends (a b : Fin 17) (ne : a ≠ b) (c : Nat) :
    (∃ D : Device 17 16, limited D a c ∧ limited D b c) ↔ 9 ≤ c := by
  rw [Group.pair_exact (by decide) 16 c ne]
  omega

theorem missing_one_turn (a b : Fin 17) (ne : a ≠ b) :
    (∃ D : Device 17 15, limited D a 8) ∧
    ¬(∃ D : Device 17 15, limited D a 8 ∧ limited D b 8) := by
  rw [individual (by decide),Group.pair_exact (by decide) 15 8 ne]
  decide

theorem physical_bits (b : Nat) :
    (∃ D : Device 17 16, fits D (fun _ => 17) ∧ sized D (2^b)) ↔ 9≤b := by
  rw [three_prices]
  constructor
  · rintro ⟨h,_⟩
    apply Nat.le_of_not_gt
    intro u
    have e := Nat.pow_le_pow_right (n:=2) (by decide) (show b≤8 by omega)
    omega
  · intro h
    exact ⟨Nat.le_trans (show 273 ≤ 2^9 by decide) (Nat.pow_le_pow_right (by decide) h),
      Nat.le_refl _⟩

theorem count : Registry.size 17 16 = 596912721 := Census.count

theorem thirty_bits (b : Nat) : Registry.menu 17 16 (2^b) ↔ 30≤b := by
  rw [Registry.menu_iff (by decide),count]
  constructor
  · intro h
    apply Nat.le_of_not_gt
    intro u
    have e := Nat.pow_le_pow_right (n:=2) (by decide) (show b≤29 by omega)
    omega
  · intro h
    exact Nat.le_trans (show 596912721 ≤ 2^30 by decide) (Nat.pow_le_pow_right (by decide) h)

end Orchard
