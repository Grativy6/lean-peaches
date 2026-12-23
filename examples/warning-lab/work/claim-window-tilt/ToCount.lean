import CenterShift
namespace Window.Turn
open Window.K Window.Warning

theorem norm_step (j : ℕ) :
    norm (j+1) = 2*((j:ℤ)+1)*norm j := by
  rw [norm,norm,pow_succ,Nat.factorial_succ]
  push_cast
  ring

theorem norm_pos (k : ℕ) : 0<norm k := by unfold norm;positivity

theorem scaled (n j : ℕ) :
    2*((n:ℤ)-j)*(norm j*choose n j)=norm (j+1)*choose n (j+1) := by
  have eq := congrArg (Nat.cast : ℕ → ℤ) (adjacent n j)
  push_cast at eq
  rw [norm_step]
  linear_combination -2*norm j*eq

theorem at_falling (k j n : ℕ) :
    form j (falling k j) (shift k n)=norm j*choose n j := by
  induction j with
  | zero => simp [form,falling,norm,choose]
  | succ j ih =>
    rw [falling_step,ih,show shift k n+offset k j=2*((n:ℤ)-j) by unfold shift offset;ring,scaled]

theorem at_terms (k j n : ℕ) :
    form j (terms k j) (shift k n)=norm j*ways n j := by
  induction j with
  | zero => simp [form,terms,norm,zero_limit]
  | succ j ih =>
    rw [term_step,at_falling,ih,increment,norm_step]
    push_cast
    ring

theorem at_center (k n : ℕ) : poly k (shift k n) = norm k*ways n k :=
  at_terms _ _ _

theorem at_hit {k n : ℕ} (hit : Extra n k) :
    k<n ∧ ∃ b : ℕ, poly k (shift k n)=norm k*2^b := by
  obtain ⟨l,b,e⟩ := (power_iff _ _).mp hit
  exact ⟨l,b,by rw [at_center,e,Nat.cast_pow,Nat.cast_ofNat]⟩

theorem exact_hit (k n : ℕ) :
    Extra n k ↔ k<n ∧ ∃ b : ℕ, poly k (shift k n)=norm k*2^b := by
  refine ⟨at_hit,?_⟩
  rintro ⟨l,b,e⟩
  rw [at_center] at e
  have h := mul_left_cancel₀ (norm_pos k).ne' e
  exact (power_iff _ _).mpr ⟨l,b,by exact_mod_cast h⟩

end Window.Turn
