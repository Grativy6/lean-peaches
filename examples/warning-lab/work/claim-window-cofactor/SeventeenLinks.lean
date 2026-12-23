import Steps
noncomputable section
namespace Window.Cofactor
open Window.K Window.Warning Window.Inside Finset

variable {n k d c j N p a b i y t h r m : ℕ}
variable {e u v j' q x z : ℕ}

theorem chain (eq : ways n 16=2^b) (div : 17∣b) : 14688∣b :=
  force3672 eq (force1836 eq (force612 eq (force204 eq (force68 eq (force17 eq div)))))

theorem equivalence (eq : ways n 16=2^b) : 17∣b ↔ 14688∣b :=
  ⟨chain eq,fun prior => dvd_trans (by decide) prior⟩

theorem two_bases (hp : p.Prime) (div : 17∣a)
    (eq : ways n 16=2^(a*p^e)) : 32∣a ∨ 27∣a := by
  have jump := chain eq (div.trans (dvd_mul_right a (p^e)))
  by_contra! v
  have x := need_base (q:=2) (i:=5) Nat.prime_two hp ((by decide : 2^5∣14688).trans jump) v.1
  have y := need_base (q:=3) (i:=3) (by decide) hp ((by decide : 3^3∣14688).trans jump) v.2
  omega

theorem missing17 (hp : p.Prime) (n e : ℕ) :
    (∑ j∈range 17, n.choose j)≠2^(17*p^e) := by
  rw [←show ways n 16=_ from Window.Center.standard_count n 16]
  intro h
  exact (by decide : ¬(32∣17 ∨ 27∣17)) (two_bases hp (dvd_refl _) h)

end Window.Cofactor
