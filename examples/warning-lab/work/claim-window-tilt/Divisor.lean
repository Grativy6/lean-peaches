import Grid
namespace Window.Turn

theorem odd_second (t : ℕ) : ∃ a : ℤ, value (2*t+1) second=4*(2*a+1) := by
  refine ⟨4+part t 1+part t 2,?_⟩
  rw [second_expansion];ring

theorem odd_fourth (t : ℕ) : ∃ a : ℤ, value (2*t+1) fourth=64*(2*a+1) := by
  refine ⟨1540+110*part t 1+8*part t 2+6*part t 3+3*part t 4,?_⟩
  rw [fourth_expansion];ring

theorem odd_eighth (t : ℕ) : ∃ a : ℤ, value (2*t+1) eighth=114688*(2*a+1) := by
  refine ⟨276355+60580*part t 1+14338*part t 2+4146*part t 3+1398*part t 4+
    540*part t 5+315*part t 6+180*part t 7+45*part t 8,?_⟩
  rw [eighth_expansion];ring

def Grid (F : Tape) (m : ℕ) := ∀ t : ℕ, (m:ℤ) ∣ value (2*t+1) F

theorem grid2 : Grid second 4 := by
  intro t
  obtain ⟨a,h⟩ := odd_second t
  exact ⟨_,h⟩

theorem grid4 : Grid fourth 64 := by
  intro t
  obtain ⟨a,h⟩ := odd_fourth t
  exact ⟨_,h⟩

theorem grid8 : Grid eighth 114688 := by
  intro t
  obtain ⟨a,h⟩ := odd_eighth t
  exact ⟨_,h⟩

theorem exact_grid {F : Tape} {m : ℕ} (h : Grid F m)
    (g : Nat.gcd (value 1 F).natAbs (value 3 F).natAbs=m) (r : ℕ) :
    Grid F r ↔ r∣m := by
  constructor
  · intro member
    rw [←g]
    have first : (r:ℤ) ∣ value 1 F := by simpa using member 0
    have second' : (r:ℤ) ∣ value 3 F := by simpa using member 1
    exact Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr first) (Int.natAbs_dvd_natAbs.mpr second')
  · exact fun d t => dvd_trans (Int.natCast_dvd_natCast.mpr d) (h t)

theorem full_grids (r : ℕ) :
    (Grid second r ↔ r∣4) ∧ (Grid fourth r ↔ r∣64) ∧ (Grid eighth r ↔ r∣114688) :=
  ⟨exact_grid grid2 (by decide +kernel) r,exact_grid grid4 (by decide +kernel) r,
    exact_grid grid8 (by decide +kernel) r⟩

theorem on_shift {n m : ℕ} {F : Tape} (h : Grid F m) (lo : 7≤n) :
    (m:ℤ) ∣ value (shift 16 n) F := by
  rw [show shift 16 n=2*((n-7:ℕ):ℤ)+1 by unfold shift;omega]
  exact h _

end Window.Turn
