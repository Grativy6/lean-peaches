import RunWitness

noncomputable section
namespace Stripes.Run
open Polynomial Center Address Density

variable {k N a e q : ℕ}

theorem falling_next (a k : ℕ) :
    (falling (a+1)).eval (k:ℤ)=((k:ℤ)-a)*(falling a).eval (k:ℤ) := by
  cases a with
  | zero => simp [falling,base]
  | succ a => simp [falling,base]

/-- A fixed low word already at least a bounds the order of every
    factor of the falling factorial by e-1. -/
theorem falling_move (inside : a ≤ k%2^e) (move : (2:ℤ)^(e+q) ∣ (N:ℤ)) :
    ∃ u, OrderTwo u ((falling a).eval (k:ℤ)) ∧
       (2:ℤ)^(u+q+1) ∣ (falling a).eval ((N+k:ℕ):ℤ)-(falling a).eval (k:ℤ) := by
  induction a with
  | zero => exact ⟨0,by simpa [falling] using OrderTwo.pow 0,by simp [falling]⟩
  | succ i ih =>
    obtain ⟨u,ord,change⟩ := ih (by omega)
    have low : i < k := lt_of_lt_of_le inside (Nat.mod_le _ _)
    obtain ⟨t,price⟩ := OrderTwo.exists_of_ne (show (k:ℤ)-i ≠ 0 by omega)
    have short : t < e := by
      by_contra! big
      have same : i ≡ k [MOD 2^e] := Nat.modEq_iff_dvd.mpr (by
        rw [Nat.cast_pow,Nat.cast_ofNat]
        exact dvd_trans (pow_dvd_pow _ big) price.lower)
      have lt := Nat.mod_lt k (Nat.two_pow_pos e)
      unfold Nat.ModEq at same
      rw [Nat.mod_eq_of_lt (by omega : i < 2^e)] at same
      omega
    have other : (2:ℤ)^u ∣ (falling i).eval ((N+k:ℕ):ℤ) := by
      have part := dvd_trans (pow_dvd_pow (2:ℤ) (by omega : u ≤ u+q+1)) change
      simpa using dvd_add part ord.lower
    rw [falling_next,falling_next,Nat.cast_add]
    refine ⟨t+u,price.mul ord,?_⟩
    rw [show ∀ z w : ℤ, ((N:ℤ)+k-i)*z-(k-i:ℤ)*w =
        ((k:ℤ)-i)*(z-w)+(N:ℤ)*z from fun _ _ => by ring]
    apply dvd_add
    · rw [show t+u+q+1=t+(u+q+1) by omega,pow_add]
      exact mul_dvd_mul price.lower change
    · apply dvd_trans _ (mul_dvd_mul move other)
      rw [← pow_add]
      exact pow_dvd_pow _ (by omega)

theorem weight_product (k a : ℕ) :
    (a.factorial:ℤ)*w k a = (-2:ℤ)^a*(falling a).eval (k:ℤ) := by
  rw [falling_at,w]
  ring

theorem constant_move (inside : a ≤ k%2^e) (move : (2:ℤ)^(e+q) ∣ (N:ℤ)) :
    High ((w (N+k) a:ℚ)-w k a) ((cost k a:ℤ)+q+1) := by
  obtain ⟨u,ord,change⟩ := falling_move inside move
  have known : OrderTwo (cost k a) (w k a) :=
    (OrderTwo.signed_pow a).mul
      (nat_price (Nat.choose_pos (inside.trans (Nat.mod_le _ _))))
  have full := (factorial_order a).mul known
  rw [weight_product] at full
  have eq := full.unique ((OrderTwo.signed_pow a).mul ord)
  have extra : (2:ℤ)^(vf a+(cost k a+q+1)) ∣
      (a.factorial:ℤ)*(w (N+k) a-w k a) := by
    rw [mul_sub,weight_product,weight_product,← mul_sub,
      show vf a+(cost k a+q+1)=a+(u+q+1) by omega,pow_add]
    exact mul_dvd_mul (OrderTwo.signed_pow a).lower change
  rw [← Int.cast_sub,show (cost k a:ℤ)+q+1=((cost k a+q+1:ℕ):ℤ) by push_cast; rfl,
    Moments.high_int]
  exact (factorial_order a).cancel_lower extra

end Stripes.Run
