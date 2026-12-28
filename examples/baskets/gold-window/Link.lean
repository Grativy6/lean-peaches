import GoldenResidual
import Dial

/- Client of the public Review 18 definition and the executable integer dial. -/
noncomputable section
namespace GoldLink
open Real Review18.Gold

theorem slope : 6 * beta = 9 - 3*Real.sqrt 5 := by
  unfold beta
  rw [Real.goldenRatio_sq]
  have r : (0:ℝ) < Real.goldenRatio+1 := by unfold Real.goldenRatio;positivity
  rw [←div_eq_mul_inv,div_eq_iff r.ne']
  unfold Real.goldenRatio
  nlinarith [Real.sq_sqrt (show (0:ℝ)≤5 by norm_num)]

theorem between (n : ℤ) (u : 0≤n) :
    (Dial.near n : ℝ)-1/2 < 3*n*Real.sqrt 5 ∧
      3*n*Real.sqrt 5 < (Dial.near n : ℝ)+1/2 := by
  let r := Dial.root (180*n*n)
  have b := Dial.basic (i:=180*n*n) (by positivity)
  change 0≤r ∧ r*r≤180*n*n ∧ 180*n*n<(r+1)*(r+1) at b
  let k := Dial.near n
  have h : k=(r+1)/2 := rfl
  have m : 2*k-1≤r ∧ r+1≤2*k+1 := by omega
  have c : (2*k-1)*(2*k-1)≠180*n*n := by
    rw [show (2*k-1)*(2*k-1)=4*(k*k-k)+1 by ring,
       show (180:ℤ)*n*n=4*(45*n*n) by ring];omega
  have d : (r:ℝ)*r≤180*n*n ∧ 180*(n:ℝ)*n<(r+1)*(r+1) := by exact_mod_cast b.2
  have hs : (6*(n:ℝ)*Real.sqrt 5)^2=180*n*n := by
    rw [mul_pow,Real.sq_sqrt (by norm_num)];ring
  have y : (0:ℝ)≤6*(n:ℝ)*Real.sqrt 5 := by positivity
  have a : (2:ℝ)*k-1≤r ∧ (r:ℝ)+1≤2*k+1 := by exact_mod_cast m
  have rn : (0:ℝ)≤r := by exact_mod_cast b.1
  change (k:ℝ)-1/2 < _ ∧ _ < (k:ℝ)+1/2
  have f : (r:ℝ) ≤ 6*n*Real.sqrt 5 := by nlinarith
  constructor
  · by_contra! t
    have w : 2*(k:ℝ)-1=6*n*Real.sqrt 5 := by linarith
    apply c
    have e : ((2:ℝ)*k-1)*(2*k-1)=180*n*n := by rw [w,←pow_two];exact hs
    exact_mod_cast e
  · nlinarith

theorem axis_eq (n : ℕ) : axis beta n=Dial.axis n := by
  rw [axis,Int.floor_eq_iff,Dial.axis]
  have h := between (n:ℤ) (by omega)
  have s := congrArg (fun x : ℝ => x*n) slope
  push_cast at h ⊢
  constructor <;> linarith

def residual (n : ℕ) := 3 * (Review18.Gold.error beta (axis beta) n) / Real.pi
theorem normalized (n : ℕ) : residual n=(Dial.near n : ℝ)-3*n*Real.sqrt 5 := by
  unfold residual Review18.Gold.error
  rw [div_eq_iff Real.pi_ne_zero,axis_eq,Dial.axis]
  push_cast
  have s := congrArg (fun x : ℝ => Real.pi*x*n) slope
  linarith

theorem printed (n m : ℕ) :
    ⌊(m:ℝ)*residual n+1/2⌋=Dial.gap m n := by
  rw [Int.floor_eq_iff,normalized,Dial.gap]
  have h := between ((m:ℤ)*n) (by positivity)
  push_cast at h ⊢
  constructor <;> linarith

theorem instrument (n m : ℕ) :
    (axis beta n%6,⌊(m:ℝ)*residual n+1/2⌋)=Dial.display m n := by
  rw [axis_eq,printed];rfl
end GoldLink
