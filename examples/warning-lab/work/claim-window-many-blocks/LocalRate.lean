import CutAt
noncomputable section
namespace Window.Many
open Finset Window.High Window.Block Window.K Window.Warning

variable {g d i x y : ℕ} {f : ℕ → R}

def slope (d i x : ℕ) (f : ℕ → R) :=
  (-1:R)^d * ((x-1).choose (i-1) : R) * ((x-i-1).choose (d-i):R) * f x

theorem signed_fact (pi : 0 < i) (le : i≤d) (px : i≤x) (f : ℕ → R) :
    (bill d i:R)*(signed (x-1) d*f x) = ((x:R)-i)*slope d i x f := by
  have v := congrArg (fun b : ℕ => (b:R)) (root_fact px pi le)
  simp only [Nat.cast_mul,Nat.cast_sub px] at v
  unfold signed slope
  linear_combination (-1:R)^d*f x*v

theorem slope_unit (hi : d≤2^(g+1)) (pi : 0 < i) (le : i≤d)
    (h : LaneAt g i x) (gt : i<x) (o : ∀ a, Block.One (f a)) :
    Block.One (slope d i x f) :=
  (((negative_one d).mul (entry_one hi pi le h)).mul (exit_one hi pi le h gt)).mul (o _)

theorem slope_balance (hi : d≤2^(g+1)) (pi : 0 < i) (le : i≤d)
    (px : i<x) (py : i<y) (sm : Smooth f) :
    balance g x y (slope d i x f) (slope d i y f) := by
  unfold slope
  rw [Nat.sub_sub x,Nat.sub_sub y]
  exact (((balance.constant _ _ _ _).mul
    (balance.choose (by omega) (by omega) (by omega))).mul
    (balance.choose (by omega) (by omega) (by omega))).mul (balance.smooth sm _ _ _)

theorem linear_here (hi : d≤2^(g+1)) (pi : 0 < i) (le : i≤d)
    (a : LaneAt g i x) (b : LaneAt g i y) (o : ∀ j, Block.One (f j)) (sm : Smooth f) :
    ∃ z : R, Block.One z ∧
      (bill d i:R)*(signed (x-1) d*f x - signed (y-1) d*f y) = ((x:R)-y)*z := by
  rw [mul_sub,signed_fact pi le a.1,signed_fact pi le b.1]
  rcases Nat.eq_or_lt_of_le a.1 with rfl|xlarge
  · rcases Nat.eq_or_lt_of_le b.1 with rfl|ylarge
    · exact ⟨1,by simp [Block.One],by ring⟩
    · exact ⟨_,slope_unit hi pi le b ylarge o,by ring⟩
  rcases Nat.eq_or_lt_of_le b.1 with rfl|ylarge
  · exact ⟨_,slope_unit hi pi le a xlarge o,by ring⟩
  obtain ⟨c,C⟩ := slope_balance hi pi le xlarge ylarge sm
  obtain ⟨h,H⟩ := lane_factor a
  rw [pow_succ] at H
  refine ⟨_,(slope_unit hi pi le b ylarge o).add (dvd_mul_right 2 (h*c)),?_⟩
  linear_combination (slope d i x f - slope d i y f)*H + 2*h*C

end Window.Many
