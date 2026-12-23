import MiddlePrice
noncomputable section
namespace Window.PowerGap
open Window.FactorGap Window.Beyond Finset Window.K Window.Warning Window.Center

set_option exponentiation.threshold 9000
variable {C N d k X Y : ℕ}

/-- All constants in this condition are integers. X and Y bound the quotients j. -/
structure Extent (C k X Y N : ℕ) : Prop where
  base : 256≤C
  wide : C^1024≤k
  left : k≤C^11*X
  right : Y≤C^3*k
  bottom : k^2≤512*N
  top : N≤C^2*k^2

theorem Extent.fits (h : Extent C k X Y N) (pd : 0<d) (ld : d≤C^90) :
    Panel N d (C^328) (C^99) X Y (C^126) := by
  have big := h.base
  have p : 0<C := by omega
  have pk := (pow_pos p _).trans_le h.wide
  have npos : 0<N := by
    by_contra! bad
    have := h.bottom
    have := pow_pos pk 2
    omega
  have room : 0<X := by
    by_contra! bad
    have l := h.left
    rw [show X=0 by omega,mul_zero] at l;omega
  refine ⟨room,pd,one_lt_pow₀ (by omega) (by decide),?_,?_,?_⟩
  · apply le_trans _ (Nat.le_mul_of_pos_left _ pd)
    apply Nat.le_of_mul_le_mul_left _ (show 0<C^33 by positivity)
    calc
      _ ≤ C^33*((C^328)^3*(C^2*k^2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h.top)
      _ = C^1019*k^2 := by ring
      _ ≤ k*k^2 := Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right p (by decide : 1019≤1024)).trans h.wide)
      _ = k^3 := by ring
      _ ≤ (C^11*X)^3 := Nat.pow_le_pow_left h.left _
      _ = C^33*X^3 := by ring
  · have row : 512≤C^2 := by nlinarith
    calc
      _ ≤ C^90*(C^3*k)^2 := Nat.mul_le_mul ld (Nat.pow_le_pow_left h.right _)
      _ = C^96*k^2 := by ring
      _ ≤ C^96*(C^2*N) := Nat.mul_le_mul_left _ (h.bottom.trans (Nat.mul_le_mul_right _ row))
      _ = C^98*N := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right
        (Nat.pow_lt_pow_right (by omega : 1<C) (by decide : 98<328)) npos
  calc
    _ ≤ C^99*(C^2*(C^11*X)^2) := Nat.mul_le_mul_left _ (h.top.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.left _)))
    _ = C^123*X^2 := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right p (by decide : 123≤126))
      (Nat.le_mul_of_pos_left _ pd)

theorem enough_money (big : 256≤C) (wide : C^1024≤k) (right : Y≤C^3*k) :
    C^94 * charge (C^328) (C^99) Y (C^126) ≤ C^99*k := by
  have p : 0<C := by omega
  have pow_le (r : ℕ) (small : r≤1024) : C^r≤k :=
    (Nat.pow_le_pow_right p small).trans wide
  have step : C^324*(2*Y/(C^328)) ≤ 2*k := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos p 328)
    calc
      _ = C^324*((2*Y/(C^328))*C^328) := by ring
      _ ≤ C^324*(2*(C^3*k)) := Nat.mul_le_mul_left _ ((Nat.div_mul_le_self ..).trans
        (Nat.mul_le_mul_left 2 right))
      _ = C^327*(2*k) := by ring
      _ ≤ _ := by
        rw [mul_comm _ (C^328)]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right p (by decide : 327≤328))
  have take : C^99*(C^99*C^126*(2*Y/C^328+1)+C^328)≤4*k := by
    rw [show C^99*(C^99*C^126*(2*Y/C^328+1)+C^328) =
        C^324*(2*Y/C^328)+C^324+C^427 by ring]
    have := pow_le 324 (by decide);have := pow_le 427 (by decide);omega
  have fee : charge (C^328) (C^99) Y (C^126)≤13*(C^3*k) := by
    unfold charge
    have := Nat.le_mul_of_pos_left k (pow_pos p 3)
    omega
  calc
    _ ≤ C^94*(13*(C^3*k)) := Nat.mul_le_mul_left _ fee
    _ = (C^97*13)*k := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ (by omega : 13≤C)).trans
      (by rw [←pow_succ];exact Nat.pow_le_pow_right p (by decide)))

end Window.PowerGap
