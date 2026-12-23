import Screen19
namespace Window.Nineteen
open Window.Growing

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
set_option Elab.async false

def proposal : ℕ := 169365144132113139068628680504392171428477773119552770

theorem forty_two : spine 42=proposal :=
  verifies_corner 450992207070288158419593401683277588662422766308711542
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem initial_part {d : ℕ} (h : d≤42) : spine d=proposal%19^d := by
  rw [←forty_two]
  exact (Eq.trans (compatible h) (Nat.mod_eq_of_lt (chosen d).1)).symm

theorem read_next {d : ℕ} (h : d<42) : next d=proposal%19^(d+1)/19^d := by
  rw [next,initial_part h]

theorem marks : next 8=17 ∧ next 17=17 ∧ next 29=17 ∧ next 30=17 := by
  rw [read_next (by decide : 8<42),read_next (by decide : 17<42),
      read_next (by decide : 29<42),read_next (by decide : 30<42)]
  decide +kernel

theorem three_returns :
    corner 0=5 ∧ corner 1=347 ∧ corner 2=45833 ∧ corner 3=45833 ∧
    corner 4=4737389 := by
  simp only [corner,initial_part (by decide : 0≤42),initial_part (by decide : 1≤42),
    initial_part (by decide : 2≤42),initial_part (by decide : 3≤42),initial_part (by decide : 4≤42)]
  decide +kernel

theorem missed :
    stop 17=some 1 ∧ stop 23=some 2 ∧ stop 689=some 3 ∧ stop 347=some 4 ∧
    stop 45833=some 6 := by
  exact ⟨first_stop (d:=0) (by decide +kernel) (by decide +kernel),
    first_stop (d:=1) (by decide +kernel) (by decide +kernel),
    first_stop (d:=2) (by decide +kernel) (by decide +kernel),
    first_stop (d:=3) (by decide +kernel) (by decide +kernel),
    first_stop (d:=5) (by decide +kernel) (by decide +kernel)⟩

theorem permanent : stop 1031=none := by
  apply (away 1 _ ?_).mpr
  · exact (check_iff 1031 3).mp (by decide +kernel)
  · rw [three_returns.2.1]
    decide +kernel

theorem contrast :
    Attainable 16 (19^5) 45833 ∧ ¬Attainable 16 (19^6) 45833 ∧
    (∀ d, Attainable 16 (19^d) 1031) := by
  have e := first_miss missed.2.2.2.2
  exact ⟨e.1 _ (by decide),e.2 _ le_rfl,(all_digits 1031).mp permanent⟩

theorem once_around (s : ℕ) : loss s 342=37 ∨ loss s 342=38 := by
  have e := window 1 s
  rwa [show due 1=342 by decide,show (79:ℕ)*342/720=37 by decide] at e

end Window.Nineteen
