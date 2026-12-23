import FourScales
namespace Window.Turn
open Window.K Window.Warning

-- An integer comparison keeps the slack from both the coefficient and
-- the factor of two in the center. All logarithms are floor binary.
theorem lower_scale {n g s : ℕ} {fee grid : ℤ} (pos : 0<n) (fp : 0<fee)
    (h : shift 16 n*grid < (2:ℤ)^g*fee)
    (room : 2*(n:ℤ)*fee ≤ shift 16 n*grid*(2:ℤ)^(s+2)) :
    n.log2≤g+s := by
  by_contra! bad
  have ex : g+(s+2) ≤ n.log2+1 := by omega
  have lift : (2:ℤ)^(n.log2)≤n := by exact_mod_cast Nat.log2_self_le pos.ne'
  have limit : (2:ℤ)^(g+(s+2))≤2*n := by
    apply (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) ex).trans
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left lift (by decide)
  have t := mul_lt_mul_of_pos_right h (by positivity : (0:ℤ)<2^(s+2))
  rw [mul_right_comm ((2:ℤ)^g),←pow_add] at t
  exact (lt_of_le_of_lt room t).not_ge (mul_le_mul_of_nonneg_right limit fp.le)

theorem parity_scale {n m g : ℕ} (hi : bigStart≤n) (later : n<m) (step : 0<g)
    (eq : poly 16 (shift 16 m)=((2:ℤ)^g)^2*poly 16 (shift 16 n)) :
    n.log2≤g+22 := by
  have h := (parity hi later (two step) eq).2
  unfold bigStart at hi
  apply lower_scale (by omega : 0<n) (by decide) h
  unfold shift
  norm_num
  omega

theorem four_scale {n m g : ℕ} (hi : bigStart≤n) (later : n<m) (step : 0<g)
    (eq : poly 16 (shift 16 m)=((2:ℤ)^g)^4*poly 16 (shift 16 n)) :
    n.log2≤g+15 := by
  unfold bigStart at hi
  have h := (four (by omega) later (two step) eq).2
  apply lower_scale (by omega : 0<n) (by decide) h
  unfold shift
  norm_num
  omega

theorem eight_scale {n m g : ℕ} (hi : bigStart≤n) (later : n<m) (step : 0<g)
    (eq : poly 16 (shift 16 m)=((2:ℤ)^g)^8*poly 16 (shift 16 n)) :
    n.log2≤g+8 := by
  unfold bigStart at hi
  have h := (eight (by omega) later (two step) eq).2
  apply lower_scale (by omega : 0<n) (by decide) h
  unfold shift
  norm_num
  omega

theorem sixteen_scale {n m g : ℕ} (hi : bigStart≤n) (later : n<m) (step : 0<g)
    (eq : poly 16 (shift 16 m)=((2:ℤ)^g)^16*poly 16 (shift 16 n)) :
    n.log2≤g+3 := by
  unfold bigStart at hi
  have h := (line16 (by omega) later (two step) eq).2
  apply lower_scale (grid:=1) (fee:=18) (by omega : 0<n) (by decide) (by simpa using h)
  unfold shift
  norm_num
  omega

def Limit (p s : ℕ) := ∀ n m, n<m → Extra n 16 → n≠33 → Extra m 16 →
  exponent 16 n%p=exponent 16 m%p →
  exponent 16 n+p*(n.log2-s) ≤ exponent 16 m

theorem limit_of_scale (p s : ℕ)
    (scale : ∀ {n m g : ℕ}, bigStart≤n → n<m → 0<g →
      poly 16 (shift 16 m)=((2:ℤ)^g)^p*poly 16 (shift 16 n) → n.log2≤g+s) :
    Limit p s := by
  intro n m l a ne b same
  obtain ⟨g,u,e,q⟩ := ratio_scale (p:=p) (by decide) l a b same
  have le := scale (beyond a ne).2 l u q
  rw [exponent,exponent,e]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left p (by omega)) _

theorem all_four : Limit 2 22 ∧ Limit 4 15 ∧ Limit 8 8 ∧ Limit 16 3 :=
  ⟨limit_of_scale _ _ parity_scale,limit_of_scale _ _ four_scale,
    limit_of_scale _ _ eight_scale,limit_of_scale _ _ sixteen_scale⟩

end Window.Turn
