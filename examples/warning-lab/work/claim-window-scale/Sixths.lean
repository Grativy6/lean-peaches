import GridPrice
namespace Window.Scale
open Window.Turn Window.EvenRoot

-- One sixth is small enough because (7/5)^2 = 49/25 < 2.
def Band (v a : ℤ) := 5*a≤6*|v| ∧ 6*|v|≤7*a

theorem head_band {s j : ℕ} {f : ℕ → ℤ} {x : ℤ}
    (xp : 1≤x) (l : j≤s) (init : ∀ i<j, f i=0)
    (nz : f j≠0) (paid : 6*budget s f≤x) :
    Band (form s f x) (|f j| * x^(s-j)) := by
  have np : 0≤x := by omega
  have t := off_head xp l init
  let a := f j*x^(s-j)
  have top : |a|=|f j| * x^(s-j) := by
    unfold a
    rw [abs_mul,abs_pow,abs_of_nonneg np]
  have amount : 6*|form s f x-a|≤x^(s-j) := by
    apply le_of_mul_le_mul_left _ (by omega : 0<x)
    have m := mul_le_mul_of_nonneg_right paid (pow_nonneg np (s-j))
    unfold a
    linarith only [t,m]
  have absdiff := abs_abs_sub_abs_le (form s f x) a
  have c : 1≤|f j| := by have := abs_pos.mpr nz;omega
  have le : x^(s-j)≤|a| := by
    rw [top]
    exact le_mul_of_one_le_left (by positivity) c
  rw [abs_le] at absdiff
  unfold Band
  omega

def start (m d : ℕ) := 6*mass m+6*slack m+(2:ℤ)^d*slack m

theorem dominates {m d : ℕ} {x : ℤ} (pos : 0<m) (hi : start m d≤x) :
    1≤x ∧ 6*mass m≤x ∧ 6*slack m≤x ∧ size m d≤x := by
  have a := mass_positive m
  have b := slack_positive pos
  have := mul_pos (show (0:ℤ)<2^d by positivity) b
  unfold start at hi
  unfold size
  omega

theorem bands {m d : ℕ} {x : ℤ} (pos : 0<m) (hi : start m d≤x) :
    Band (H m x) (D m*x^m) ∧ Band (R m x) (|firstSign m| * x^(2*m-skip m)) := by
  obtain ⟨p,a,b,_⟩ := dominates pos hi
  constructor
  · have t := head_band (f:=coeffRoot m) p (Nat.zero_le m) (by simp)
      (by rw [top];exact (positive_scale m).ne') a
    rwa [top,abs_of_pos (positive_scale m),Nat.sub_zero] at t
  · exact head_band (f:=delta m) p (skip_spec pos).2.1 (skip_spec pos).2.2.2 (first_error pos) b

theorem strict_ratio {x y : ℤ} {m d : ℕ} (pos : 0<m) (paid : start m d ≤ x) (le : x≤y) :
    |H m x| * |R m y|<2*(|H m y| * |R m x|) := by
  have yp : start m d≤y := by omega
  have a := (bands pos paid).1.2
  have b := (bands pos yp).2.2
  have c := (bands pos yp).1.1
  have e := (bands pos paid).2.1
  have p := (dominates pos paid).1
  have xp : 0<x := by omega
  have yq : 0<y := by omega
  let r := 2*m-skip m
  have bl : r≤m := by unfold r;have := (skip_spec pos).1;omega
  have move : x^m*y^r ≤ y^m*x^r := by
    have move := pow_le_pow_left₀ xp.le (show x≤y by omega) (m-r)
    have lx : x^m=x^r*x^(m-r) := by rw [←pow_add,Nat.add_sub_of_le bl]
    have ly : y^m=y^r*y^(m-r) := by rw [←pow_add,Nat.add_sub_of_le bl]
    rw [lx,ly]
    linear_combination x^r*y^r*move
  have dp := positive_scale m
  have fp : 0 < |firstSign m| := abs_pos.mpr (first_error pos)
  have strict : 49*(x^m*y^r)<50*(y^m*x^r) := by
    have u : 0<y^m*x^r := by positivity
    omega
  have top := mul_le_mul a b (by positivity) (by positivity)
  have low := mul_le_mul c e (by positivity) (by positivity)
  have h := mul_lt_mul_of_pos_left strict (mul_pos dp fp)
  unfold r at h
  linarith only [top,low,h]

end Window.Scale
