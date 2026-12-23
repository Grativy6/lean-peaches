import ScalePay
namespace Window.Block
open Finset Window.K Window.Warning

variable {n k d : ℕ}

theorem above_k (k : ℕ) (lo : 3≤k) : k+1 ≤ Nat.lcmUpto k := by
  have h (j : ℕ) (p : 1≤j) (u : j≤k) : j ∣ Nat.lcmUpto k :=
    Finset.dvd_lcm (s:=Icc 1 k) (f:=id) (b:=j) (mem_Icc.mpr ⟨p,u⟩)
  have small := Nat.le_of_dvd (Nat.lcmUpto_pos _) (h k (by omega) le_rfl)
  have ne : Nat.lcmUpto k ≠ k := by
    intro eq
    have a := h (k-1) (by omega) (by omega)
    rw [eq] at a
    have b := Nat.dvd_sub a (dvd_refl (k-1))
    rw [show k-(k-1)=1 by omega] at b
    have := Nat.le_of_dvd (by decide : 0<1) b
    omega
  omega

theorem uniform_bound (lo : 5≤k) (odd : Odd k) (hit : Extra n k) :
    n+1 ≤ Nat.lcmUpto k*2 := by
  by_cases eq : n=2*k+1
  · have := above_k k (by omega)
    omega
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos _) (by decide)) (even_divisor lo odd hit eq)

theorem initial_band (lo : 5≤k) (hi : k<12) (odd : Odd k) (hit : Extra n k) :
    256*(n+1) ≤ 3*4^k := by
  obtain ⟨r,h⟩ := odd
  rcases (by omega : k=5 ∨ k=7 ∨ k=9 ∨ k=11) with rfl|rfl|rfl|rfl
  · rw [(five_iff _).mp hit];decide
  · rw [(seven_iff _).mp hit];decide
  · rw [(nine_iff _).mp hit];decide
  · by_cases eq : n=23
    · subst n;decide
    have q := no_exception_below lo (by decide) ⟨r,h⟩ hit eq
    exact (Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.lcmUpto_pos _) q)).trans (by decide +kernel)

theorem paid_band (lo : 5≤k) (odd : Odd k) (hit : Extra n k)
    (scale : d=0 ∨ 12*2^d≤k) :
    256*2^(rebate d)*(n+1) ≤ 3*4^k := by
  by_cases hi : k<12
  · have e : d=0 := scale.resolve_right (by have := Nat.two_pow_pos d;omega)
    simpa [e,rebate] using initial_band lo hi odd hit
  have big : 12*2^d≤k := by
    rcases scale with rfl|u
    · simpa using Nat.le_of_not_lt hi
    · exact u
  calc
    _ ≤ 256*2^(rebate d)*(Nat.lcmUpto k*2) :=
      Nat.mul_le_mul_left _ (uniform_bound lo odd hit)
    _ = 512*2^(rebate d)*Nat.lcmUpto k := by ring
    _ ≤ _ := scale_lcm _ _ big

theorem paid_bits (lo : 5≤k) (odd : Odd k) (hit : Extra n k)
    (scale : d=0 ∨ 12*2^d≤k) : n < 2^(2*k-(6+rebate d)) := by
  have p := paid_band lo odd hit scale
  have v : 4^k=(2:ℕ)^(2*k) := (Nat.pow_mul 2 2 k).symm
  rw [v] at p
  have w : 2^(6+rebate d) * n < (2:ℕ)^(2*k) := by
    rw [pow_add, mul_assoc]
    rw [mul_assoc,mul_add] at p
    have := Nat.two_pow_pos (2*k)
    omega
  have nz : 0<n := by have := lower_half _ _ hit;omega
  have h := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    ((Nat.le_mul_of_pos_right _ nz).trans_lt w)
  rw [←Nat.add_sub_of_le h.le,pow_add (2:ℕ) (6+rebate d)] at w
  exact Nat.lt_of_mul_lt_mul_left w

theorem five_saved (lo : 5≤k) (odd : Odd k) (hit : Extra n k) :
    n < 2^(2*k-6) := paid_bits lo odd hit (Or.inl (rfl : 0=0))

theorem square_saved (lo : 5≤k) (odd : Odd k) (hit : Extra n k)
    (scale : 12*4^d≤k) : n < 2^(2*k-(6+d*(d+2))) := by
  rw [←square_gain]
  apply paid_bits lo odd hit (Or.inr ?_)
  rw [pow_mul]
  exact scale

theorem first_sharp : Extra 11 5 ∧ 256*(11+1:ℕ)=3*4^5 ∧ ¬11<(2:ℕ)^(2*5-7) :=
  ⟨(five_iff _).mpr rfl,by decide,by decide⟩

end Window.Block
