import PairCover
noncomputable section
namespace Window.OddSurvey
open Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {n j t e : ℕ} {Q : R[X]}

theorem two_degree (h : Q.natDegree≤2) (x : R) :
    Q.eval x=Q.coeff 0+Q.coeff 1*x+Q.coeff 2*x^2 := by
  rw [eval_eq_sum_range' (show Q.natDegree<3 by omega)]
  simp [sum_range_succ]

def model (a b n : ℕ) := (n+a)^2+b

-- Three values to one extra bit determine all the other values.
theorem probe_three (h : Q.natDegree≤2) (a b : ℕ)
    (known : ∀ i : ℕ, i≤2 → (2:R)^(t+1)∣Q.eval (i:R)-(model a b i:R)) (n : ℕ) :
    (2:R)^t∣Q.eval (n:R)-(model a b n:R) := by
  obtain ⟨x,hx⟩ := known 0 (by decide)
  obtain ⟨y,hy⟩ := known 1 (by decide)
  obtain ⟨z,hz⟩ := known 2 (by decide)
  refine ⟨((n:R)-1)*(n-2)*x+2*n*(2-(n:R))*y+n*(n-1)*z,?_⟩
  apply mul_left_cancel₀ two_ne
  simp only [two_degree h,model,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
    Nat.cast_zero,pow_succ (2:R) t] at hx hy hz ⊢
  linear_combination ((n:R)-1)*(n-2)*hx+2*n*(2-(n:R))*hy+(n:R)*(n-1)*hz

def offset (xs : List ℕ) (n : ℕ) := (xs.map fun x => x-n).prod

theorem offset_eval {xs : List ℕ} (unique : xs.Nodup) (odd : Odd xs.length)
    (small : ∀ x ∈ xs, n≤x) :
    (rootsAt xs.toFinset).eval (n:R) = -(offset xs n:R) := by
  rw [rootsAt,eval_prod,offset,←List.prod_toFinset _ unique,Nat.cast_prod]
  calc
    _ = ∏ j ∈ xs.toFinset, (-1:R)*((j-n:ℕ):R) := by
      apply prod_congr rfl
      intro j hj
      rw [eval_sub,eval_X,eval_C,Nat.cast_sub (small j (List.mem_toFinset.mp hj))]
      ring
    _ = _ := by
      rw [Finset.prod_mul_distrib,prod_const,List.toFinset_card_of_nodup unique,
        odd.neg_one_pow,neg_one_mul]

def Reading (xs : List ℕ) (k t h a b i : ℕ) :=
  ¬ 2^(h+1)∣offset xs i ∧
  2^(t+1+h)∣ k.factorial*(along i k).2+offset xs i*model a b i

instance (xs : List ℕ) (k t h a b i : ℕ) : Decidable (Reading xs k t h a b i) := by
  unfold Reading;infer_instance

theorem reading_ok {xs : List ℕ} {k h a b : ℕ} {w : ℕ → R}
    (unique : xs.Nodup) (odd : Odd xs.length) (low : ∀ x∈xs, j≤x)
    (size : t+1+h≤e)
    (split : reports k-C (2^e)*adjust xs.toFinset w = rootsAt xs.toFinset*Q)
    (obs : Reading xs k t h a b j) :
    (2:R)^(t+1)∣Q.eval (j:R)-(model a b j:R) := by
  obtain ⟨no,z⟩ := obs
  have A := dvd_trans (pow_dvd_pow (2:R) size) (residual_mode split j)
  rw [reports_at,offset_eval unique odd low,neg_mul,sub_neg_eq_add] at A
  rw [along_exact] at z
  change 2^(t+1+h)∣ k.factorial*ways j k+offset xs j*model a b j at z
  have B := (cast_dvd _ _).mpr z
  rw [Nat.cast_add,Nat.cast_mul (offset xs j)] at B
  have diff := dvd_sub A B
  rw [add_sub_add_left_eq_sub,←mul_sub,pow_add (2:R) (t+1),mul_comm ((2:R)^(t+1))] at diff
  obtain ⟨m,M⟩ := small_dvd _ _ no
  have nz : (offset xs j:R)≠0 := by
    rw [Nat.cast_ne_zero];intro z;exact no (z.symm ▸ dvd_zero _)
  rw [M,mul_assoc] at diff
  exact dvd_trans (dvd_mul_left _ _) ((mul_dvd_mul_iff_left nz).mp diff)

end Window.OddSurvey
