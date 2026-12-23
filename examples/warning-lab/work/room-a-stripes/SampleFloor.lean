import OrderTwo
import StripeInterpolation
import Cleared
import Mathlib.Data.Nat.Choose.Factorization

noncomputable section
namespace Stripes.Density
open Polynomial Window.Settling

def vf (n : ℕ) := (n.factorial).factorization 2

theorem factorial_order (n : ℕ) : OrderTwo (vf n) n.factorial := by
  have h (j : ℕ) : (2:ℤ)^j ∣ (n.factorial:ℤ) ↔ j ≤ vf n := by
    rw [vf,← Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero n)]
    norm_cast
  exact ⟨(h _).mpr le_rfl,fun bad => (Nat.not_succ_le_self _) ((h _).mp bad)⟩

theorem twice_factorial {r n : ℕ} (lo : 2*r ≤ n) : vf r+r ≤ vf n := by
  have mul : vf r + r = vf (2*r) := (Nat.factorization_factorial_mul Nat.prime_two).symm
  rw [mul]
  apply (factorial_order n).le
  apply dvd_trans (factorial_order _).lower
  exact_mod_cast Nat.factorial_dvd_factorial lo

/-- The polynomial with roots exactly 1 through m. -/
def wall : ℕ → ℤ[X]
  | 0 => 1
  | m+1 => (X-C ((m+1:ℕ):ℤ))*wall m

theorem wall_degree (m : ℕ) : (wall m).Monic ∧ (wall m).natDegree=m := by
  induction m with
  | zero => simp [wall]
  | succ m ih =>
    rw [wall]
    refine ⟨(monic_X_sub_C _).mul ih.1,?_⟩
    rw [natDegree_mul (monic_X_sub_C _).ne_zero ih.1.ne_zero,natDegree_X_sub_C,ih.2,add_comm]

theorem wall_at_zero (m : ℕ) : (wall m).eval 0 = (-1:ℤ)^m*m.factorial := by
  induction m with
  | zero => simp [wall]
  | succ m ih =>
    rw [wall,eval_mul,eval_sub,eval_X,eval_C,ih,pow_succ,Nat.factorial_succ]
    push_cast
    ring

theorem wall_nonzero {m y : ℕ} (past : m < y) : (wall m).eval (y:ℤ) ≠ 0 := by
  induction m with
  | zero => simp [wall]
  | succ m ih =>
    rw [wall,eval_mul,eval_sub,eval_X,eval_C]
    exact mul_ne_zero (by omega) (ih (by omega))

theorem wall_dvd {m : ℕ} {P : ℤ[X]}
    (zeros : ∀ i : ℕ, i < m → P.eval ((i+1:ℕ):ℤ) = 0) : wall m ∣ P := by
  induction m with
  | zero => simp [wall]
  | succ m ih =>
    obtain ⟨Q,eq⟩ := ih (fun i h => zeros i (by omega))
    have z := zeros m (Nat.lt_succ_self _)
    rw [eq,eval_mul] at z
    have dv : X-C ((m+1:ℕ):ℤ) ∣ Q :=
      dvd_iff_isRoot.mpr ((mul_eq_zero.mp z).resolve_left (wall_nonzero (Nat.lt_succ_self _)))
    rw [eq,wall,mul_comm]
    exact mul_dvd_mul (dvd_refl _) dv

/-- A scaled shift preserves the first surviving binary polynomial. -/
def step (q : ℕ) (P : ℤ[X]) := P-C ((2:ℤ)^q) * P.comp (X-1)

theorem step_layer {q h m : ℕ} {P : ℤ[X]} (pos : 0 < q) (layer : Layer P h m) :
    Layer (step q P) h m := by
  obtain ⟨R,eq,ne,deg⟩ := layer
  have same : (step q R).map red = R.map red := by
    rw [step,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,
      (red_zero _).mpr (dvd_pow_self _ pos.ne'),map_zero,zero_mul,sub_zero]
  refine ⟨step q R,?_,by rw [same];exact ne,by rw [same];exact deg⟩
  rw [eq,step,step,mul_comp,C_comp]
  ring

/-- A normalized polynomial with m consecutive nonzero-input roots
    has degree at least m. At equality its value at 0 has known order. -/
theorem floor_of_wall {P : ℤ[X]} {h D m : ℕ} (layer : Layer P h D)
    (roots : ∀ i : ℕ, i < m → P.eval ((i+1:ℕ):ℤ) = 0) :
    m ≤ D ∧ (D=m → OrderTwo (h+vf m) (P.eval 0)) := by
  obtain ⟨R,eq,nz,deg⟩ := layer
  have vanish (i : ℕ) (small : i < m) : R.eval ((i+1:ℕ):ℤ) = 0 := by
    have v := roots i small
    rw [eq,eval_mul,eval_C] at v
    exact (mul_eq_zero.mp v).resolve_left (by simp)
  obtain ⟨Q,q⟩ := wall_dvd vanish
  rw [q,Polynomial.map_mul] at nz deg
  have ne : Q.map red ≠ 0 := right_ne_zero_of_mul nz
  obtain ⟨mon,card⟩ := wall_degree m
  rw [natDegree_mul (mon.map _).ne_zero ne,mon.natDegree_map,card] at deg
  refine ⟨by omega,?_⟩
  intro same
  have high : ¬(2:ℤ) ∣ Q.eval 0 := by
    rw [← coeff_zero_eq_eval_zero]
    exact leading_unit ne (by omega)
  have sign : OrderTwo 0 ((-1:ℤ)^m) :=
    OrderTwo.unit fun bad => absurd (Int.prime_two.dvd_of_dvd_pow bad) (by decide)
  have known := (OrderTwo.pow h).mul ((sign.mul (factorial_order m)).mul (OrderTwo.unit high))
  rw [eq,q,eval_mul,eval_C,eval_mul,wall_at_zero]
  simpa using known

end Stripes.Density
