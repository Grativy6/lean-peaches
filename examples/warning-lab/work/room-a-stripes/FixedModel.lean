import FixedGap

noncomputable section
namespace Stripes.Fixed
open Center Polynomial SquareTest

variable {i b S σ v R n d : ℕ} {e f g X₀ V : ℚ} {l : ℤ}

structure Curve (e f g : ℚ) (v : ℕ) : Prop where
  first : Exact e v
  mixed : High f 0
  last : High g 0

def branch (e f g : ℚ) : ℕ → ℚ[X]
  | 0 => 0
  | n+1 => C e*X*X+C f*X*branch e f g n+C g*branch e f g n*branch e f g n

def model (b S i σ : ℕ) (e f g : ℚ) (n : ℕ) : ℚ[X] :=
  C (b:ℚ)+C (S*(2:ℚ)^(σ-i))*X+C ((2:ℚ)^σ)*branch e f g n

theorem branch_cost (ok : Curve e f g v) (n : ℕ) : Costs (branch e f g n) 0 0 := by
  induction n with
  | zero => intro j;simp [branch,High]
  | succ n ih =>
    have x := cost_X 0
    have lead := cost_C (ok.first.high.of_le (by omega : (0:ℤ) ≤ v)) 0
    exact (((lead.prod x).prod x).add (((cost_C ok.mixed 0).prod x).prod ih)).add
      (((cost_C ok.last 0).prod ih).prod ih)

theorem branch_eval (e f g x : ℚ) (n : ℕ) :
    (branch e f g (n+1)).eval x =
      e*x*x + f*x*(branch e f g n).eval x + g*(branch e f g n).eval x*(branch e f g n).eval x := by
  simp [branch,eval_add,eval_mul]

theorem branch_bound (ok : Curve e f g v) (positive : 0 ≤ l) (near : High X₀ l) (n : ℕ) :
    High ((branch e f g n).eval X₀) (2*l) := by
  induction n with
  | zero => simp [branch,High]
  | succ n ih =>
    rw [branch_eval]
    exact ((((ok.first.high.mul near).mul near).of_le (by omega)).add
      (((ok.mixed.mul near).mul ih).of_le (by omega))).add
      (((ok.last.mul ih).mul ih).of_le (by omega))

theorem branch_leading (ok : Curve e f g v) (far : (v:ℤ) < l)
    (point : Exact X₀ l) (live : 0<n) :
    Exact ((branch e f g n).eval X₀) (v+2*l) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero live.ne'
  have big := branch_bound ok (by omega) point.high k
  have first : Exact (e*X₀*X₀) (v+2*l) := by
    convert (ok.first.mul point).mul point using 1
    omega
  rw [branch_eval]
  exact (first.add (((ok.mixed.mul point.high).mul big).of_le (by omega))).add
    (((ok.last.mul big).mul big).of_le (by omega))

theorem branch_approx (ok : Curve e f g v) (positive : 0 ≤ l) (near : High X₀ l)
    (deep : High V l) (eq : V=e*X₀*X₀+f*X₀*V+g*V*V) (n : ℕ) :
    High (V-(branch e f g n).eval X₀) (((n:ℤ)+1)*l) := by
  induction n with
  | zero => simpa [branch]
  | succ n ih =>
    have extra := (branch_bound ok positive near n).of_le (by omega : l ≤ 2*l)
    have factor := ((ok.mixed.mul near).add (ok.last.mul (deep.add extra)))
    have inc := ih.mul factor
    rw [branch_eval]
    convert inc using 1
    · linear_combination eq
    push_cast
    ring

theorem model_cost (ok : Curve e f g v) (b S i σ n : ℕ) :
    Costs (model b S i σ e f g n) 0 0 := by
  have pow (r : ℕ) : High ((2:ℚ)^r) 0 := (exact_two _).high.of_le (by omega)
  have lin : High (S*(2:ℚ)^(σ-i)) 0 := (nat_high S).mul (pow _)
  exact ((cost_C (nat_high b) 0).add ((cost_C lin 0).prod (cost_X 0))).add
    ((cost_C (pow σ) 0).prod (branch_cost ok n))

theorem model_eval (b S i σ n : ℕ) (e f g x : ℚ) :
    (model b S i σ e f g n).eval x =
      b+S*(2:ℚ)^(σ-i)*x+2^σ*(branch e f g n).eval x := by
  simp [model,eval_mul,eval_add]

theorem model_start (b S i σ n : ℕ) (e f g : ℚ) :
    (model b S i σ e f g n).coeff 0=(b:ℚ) := by
  have vanish : (branch e f g n).eval 0=0 := by
    induction n with
    | zero => simp [branch]
    | succ k ih => rw [branch_eval,ih];ring
  rw [coeff_zero_eq_eval_zero,model_eval,vanish]
  ring

def offset (i σ j : ℕ) := ((j:ℚ)-i)/2^σ

theorem special_value (ok : Room i σ v R) :
    offset i σ (chosen i R) = (2:ℚ)^(R+2-σ) := by
  have := ok.big
  rw [offset,chosen]
  push_cast
  rw [add_sub_cancel_left,div_eq_iff (by positivity),← pow_add,Nat.sub_add_cancel (by omega)]

theorem at_special (ok : Room i σ v R) (curve : Curve e f g v) (b S : ℕ) :
    Exact ((model b S i σ e f g (degreeAt R)).eval (offset i σ (chosen i R)) -
      (↑(b+S*2^(R+2-i):ℕ):ℚ)) ((σ:ℤ)+v+2*↑(R+2-σ:ℕ)) := by
  have low := ok.big
  have old := ok.old
  have pos : 0 < degreeAt R := by unfold degreeAt;positivity
  have lead := branch_leading curve (by omega : (v:ℤ) < ↑(R+2-σ:ℕ)) (exact_two _) pos
  rw [model_eval,special_value ok]
  push_cast
  rw [mul_assoc (S:ℚ),← pow_add,show σ-i+(R+2-σ)=R+2-i by omega,add_sub_cancel_left]
  convert (exact_two σ).mul lead using 1
  omega

end Stripes.Fixed
