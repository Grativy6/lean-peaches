import WhatCounts
import Inherit
noncomputable section
namespace Window.Exponents
open Window.K Window.Warning Window.Inside Finset

variable {n k d c j N p a b i y t h r m : ℕ}
variable {e u v j' q x z : ℕ}

def period : ℕ := 144403552893600

theorem main : Tight period := stage8

theorem direct (s : (∑ j∈range 17, n.choose j)=2^b) :
    from_row (n%37) = some (b%period) ∧ b%33=b%period := by
  have eq : ways n 16=2^b := (Window.Center.standard_count n 16).trans s
  exact ⟨reading main (by decide +kernel) eq,
    read33 (by decide +kernel) (actual main eq)⟩

theorem all_costs (L : ℕ) :
    IsLeast {d : ℕ | 0<d ∧ ExpOnly period d} 33 ∧
    IsLeast {d : ℕ | 0<d ∧ RowOnly period d} 37 ∧
    IsLeast {d : ℕ | 0<d ∧ CountOnly period d} 37 ∧
    IsLeast {d : ℕ | 0<d ∧ Enough period d L} 37 :=
  ⟨first_exp main (by decide) (by decide),first_position main (by decide) (by decide),
    first_count main (by decide) (by decide),first_pair main (by decide) (by decide) L⟩

theorem full_contract (pos : 0<d) (L : ℕ) :
    (Enough period d L ↔ LongEnough period d) ∧
    (RowOnly period d ↔ LongEnough period d) ∧
    (CountOnly period d ↔ LongEnough period d) :=
  full_test main (by decide) pos L

theorem shared_errors (t L : ℕ) :
    ∃ x y b c, L<x ∧ L<y ∧ L<b ∧ L<c ∧ b%period=0 ∧ c%period=1 ∧
    ¬ Extra x 16 ∧ ¬ Extra y 16 ∧ Matches period x b ∧ Matches period y c ∧
    x ≡ y [MOD 2^t] ∧ ways x 16 ≡ ways y 16 [MOD 2^t] := by
  apply collide (by decide) (Nat.two_pow_pos _) L (Or.inl (by decide)) (Or.inl (by decide))
  intro q hp high _ dv
  exact ((show 2<q by omega).not_ge (Nat.le_of_dvd (by decide : 0<2)
    (hp.dvd_of_dvd_pow dv))).elim

theorem one_label (hit : Extra n 16) :
    from_row (n%37) = some (width (size n 16 false)%period) ∧
    width (size n 16 false)%33=width (size n 16 false)%period := by
  obtain ⟨_,b,e⟩ := (power_iff ..).mp hit
  rw [width_eq e]
  exact direct (n:=n) ((Window.Center.standard_count n 16).symm.trans e)

end Window.Exponents
