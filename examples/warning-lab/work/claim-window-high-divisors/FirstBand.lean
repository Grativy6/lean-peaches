import TwoRoutes
import Rows9
import Rows257
import Rows513
import Rows769
noncomputable section
namespace Window.High
open Finset Window.Block Window.K Window.Warning

variable {k n : ℕ}

theorem covered : GoodRange 9 1025 :=
   ((checked_9.join checked_257).join checked_513).join checked_769

theorem drop_top (big : 5≤k) (small : k≤1023) (odd : Odd k) (hit : Extra n k)
    (late : n≠2*k+1) : n+1∣Nat.lcmUpto k/2 := by
  by_cases e : 9≤k
  · exact half_lcm e (by omega) odd (covered k e (by omega) odd) hit late
  have := Nat.odd_iff.mp odd
  rcases (by omega : k=5 ∨ k=7) with rfl|rfl
  · exact (late ((five_iff _).mp hit)).elim
  · exact (late ((seven_iff _).mp hit)).elim

theorem cut_iff (big : 5≤k) (small : k≤1023) (odd : Odd k) (n : ℕ) :
    Extra n k ↔ n=2*k+1 ∨ (2*k+1<n ∧ n+1∣Nat.lcmUpto k/2 ∧
      (along n k).2=2^((along n k).2).log2) := by
  constructor
  · intro hit
    rcases (two_routes big odd n).mp hit with h|⟨gt,_,v⟩
    · exact .inl h
    exact .inr ⟨gt,drop_top big small odd hit gt.ne',v⟩
  · rintro (rfl|⟨gt,_,v⟩)
    · exact halfway _
    rw [along_exact] at v
    exact (power_iff _ _).mpr ⟨by omega,_,v⟩

theorem first_outside (big : 5≤k) (odd : Odd k) (a : OutsideHalf k n) :
    1025≤k ∧ (n=selected k ∨ Rival k n) := by
  have z := Nat.odd_iff.mp odd
  have li : 1025≤k := by
    by_contra! small
    exact a.2.2 (drop_top big (by omega) odd a.1 a.2.1)
  rcases (two_routes big odd n).mp a.1 with h|⟨_,h,_⟩
  · exact (a.2.1 h).elim
  exact ⟨li, ((Or.resolve_left h a.2.2).imp (fun c => c.2.2.1) id)⟩

end Window.High
