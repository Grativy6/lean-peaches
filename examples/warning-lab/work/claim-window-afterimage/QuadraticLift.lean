import PublicMeter
import PriceOfPair
import ScaleFloor
noncomputable section
namespace Window.Spill
open Window.Addresses Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

def form (u v : ℕ) (z : R) : R := z^2+u*z+v
def val (u v x : ℕ) : ℕ := x^2+u*x+v

/-- Q agrees with a known quadratic to m digits, including the divided difference. -/
def Approx (Q : R[X]) (u v m : ℕ) := ∃ H : R[X], ∀ z : R,
  Q.eval z=form u v z+2^m*H.eval z

variable {m u v k x y E h a e t : ℕ} {Q : R[X]}

theorem cast_val (u v x : ℕ) : (val u v x:R)=form u v (x:R) := by
  unfold val form
  push_cast
  rfl

theorem degree_two (low : Q.natDegree≤2) (z : R) :
    Q.eval z=Q.coeff 0+Q.coeff 1*z+Q.coeff 2*z^2 := by
  rw [eval_eq_sum_range' (show Q.natDegree<3 by omega)]
  simp [sum_range_succ]

theorem recover (low : Q.natDegree≤2)
    (check : ∀ i : ℕ, i≤2 → (2:R)^(m+1)∣Q.eval (i:R)-form u v (i:R)) :
    Approx Q u v m := by
  obtain ⟨r,r0⟩ := check 0 (by decide)
  obtain ⟨s,r1⟩ := check 1 (by decide)
  obtain ⟨t,r2⟩ := check 2 (by decide)
  let H : R[X] := (X-1)*(X-2)*C r+C 2*X*(2-X)*C s+X*(X-1)*C t
  refine ⟨H,fun z => ?_⟩
  simp only [degree_two low,form,H,eval_add,eval_mul,eval_X,eval_sub,eval_one,
    eval_ofNat,eval_C,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,pow_succ (2:R) m] at r0 r1 r2 ⊢
  apply mul_left_cancel₀ two_ne
  linear_combination (z-1)*(z-2)*r0+2*z*(2-z)*r1+z*(z-1)*r2

theorem tight {n : ℕ} (z : HasDepth n e) : Exact (n:R) e :=
  ⟨(cast_dvd ..).mpr z.1,small_dvd _ _ z.2⟩

theorem retain {r v : R} (known : Exact r e)
    (close : (2:R)^(e+1) ∣ v-r) (b : ℕ) :
    (2:R)^b ∣ v ↔ b≤e := by
  constructor
  · intro p;by_contra! hi
    have bad := dvd_sub (dvd_trans (pow_dvd_pow _ hi) p) close
    exact Nat.not_succ_le_self e ((known.iff_dvd _).mp (by simpa using bad))
  · intro p
    simpa using dvd_add (dvd_trans (pow_dvd_pow _ (p.trans (Nat.le_succ e))) close)
      ((known.iff_dvd b).mpr p)

theorem error_step {F G T : R[X]} (eq : F=G+C (2^E)*T) (x y : R) :
    (2:R)^E*(x-y)∣F.eval x-F.eval y-(G.eval x-G.eval y) := by
  obtain ⟨w,W⟩ := Polynomial.sub_dvd_eval_sub x y T
  refine ⟨w,?_⟩
  rw [eq,eval_add,eval_add,eval_mul,eval_mul,eval_C,eval_C]
  linear_combination (2:R)^E*W

/-- A disk around a has a fixed quadratic depth. The slope has t guaranteed twos. -/
def Quiet (u v m a d e t : ℕ) := HasDepth (val u v a) e ∧
  e<m ∧ t≤d ∧ t≤m ∧ 2^t ∣ 2*a+u ∧ e<d+t

instance (u v m a d e t : ℕ) : Decidable (Quiet u v m a d e t) := by
  unfold Quiet HasDepth;infer_instance

variable {d : ℕ}

theorem smooth_step (h : Approx Q u v m) (zone : Quiet u v m a d e t)
    (X : x≡a [MOD 2^d]) (Y : y≡a [MOD 2^d]) :
    (2:R)^t*((x:R)-y) ∣ Q.eval (x:R)-Q.eval (y:R) := by
  obtain ⟨P,p⟩ := h
  obtain ⟨_,_,td,tm,even,_⟩ := zone
  have sum : (2:R)^t ∣ (x:R)+y+u := by
    have A := (cast_same ..).mpr (X.of_dvd (Nat.pow_dvd_pow _ td))
    have B := (cast_same ..).mpr (Y.of_dvd (Nat.pow_dvd_pow _ td))
    have C := (cast_dvd ..).mpr even
    push_cast at C
    convert dvd_add (dvd_add A B) C using 1
    ring
  have f := mul_dvd_mul (pow_dvd_pow (2:R) tm)
    (Polynomial.sub_dvd_eval_sub (x:R) (y:R) P)
  rw [p,p y,form,form,show (x:R)^2+u*x+v+2^m*P.eval (x:R)-
    ((y:R)^2+(u:R)*y+v+2^m*P.eval (y:R)) =
    ((x:R)+y+u)*(x-y)+2^m*(P.eval (x:R)-P.eval (y:R)) by ring]
  exact dvd_add (mul_dvd_mul_right sum _) f

theorem at_base (h : Approx Q u v m) (zone : Quiet u v m a d e t) :
    (2:R)^(e+1) ∣ Q.eval (a:R)-val u v a := by
  obtain ⟨P,p⟩ := h
  rw [p,cast_val,add_sub_cancel_left]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ zone.2.1) _

theorem at_x (h : Approx Q u v m) (zone : Quiet u v m a d e t)
    (X : x≡a [MOD 2^d]) :
    (2:R)^(e+1)∣Q.eval (x:R)-val u v a := by
  have he := zone.2.2.2.2.2
  have g := smooth_step h zone X (Nat.ModEq.refl _)
  have f : (2:R)^(e+1) ∣ Q.eval (x:R)-Q.eval (a:R) := by
    apply dvd_trans (pow_dvd_pow _ (show e+1≤t+d by omega))
    rw [pow_add]
    exact dvd_trans (mul_dvd_mul_left _ ((cast_same ..).mpr X)) g
  simpa using dvd_add f (at_base h zone)

end Window.Spill
