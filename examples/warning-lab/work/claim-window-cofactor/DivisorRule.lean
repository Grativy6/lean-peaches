import Consecutive
noncomputable section
namespace Window.Cofactor
open Window.K Window.Warning Window.Inside Finset

variable {n k d c j N p a b i y t h r m : ℕ}
variable {e u v j' q x z : ℕ}

/-- Missing all nonzero positions of this cycle forces another factor. -/
theorem next_factor {A : ℕ} (eq : ways n k=2^b) (div : A∣b) (pos : 0<t)
    (wrap : (2:ℕ)^(A*t) ≡ 1 [MOD q])
    (miss : ∀ i, 0 < i → i<t → ¬ways n k ≡ 2^(A*i) [MOD q]) :
    A*t∣b := by
  obtain ⟨v,rfl⟩ := div
  apply Nat.mul_dvd_mul (dvd_refl A)
  apply Nat.dvd_of_mod_eq_zero
  by_contra r
  apply miss _ (Nat.pos_of_ne_zero r) (Nat.mod_lt _ pos)
  rw [eq]
  have z := (wrap.pow (v/t)).mul_left (2^(A*(v%t)))
  rw [←pow_mul,←pow_add,mul_assoc A t,←mul_add A,Nat.mod_add_div,one_pow,mul_one] at z
  exact z

theorem need_base (prime : q.Prime) (hp : p.Prime) (dv : q^i ∣ a*p^e)
    (miss : ¬q^i ∣ a) : p=q := by
  by_contra h
  have co := ((Nat.coprime_primes prime hp).mpr (Ne.symm h)).pow i e
  exact miss (co.dvd_of_dvd_mul_right dv)

end Window.Cofactor
