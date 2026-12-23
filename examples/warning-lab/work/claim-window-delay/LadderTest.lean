import Peel
import Cleared
import ShortBands

noncomputable section
namespace Window.Delay
open Polynomial Stripes Window.Settling

def ladder (w : ℤ) (i n : ℕ) := w * (falling i).eval (n:ℤ)

theorem ladder_form (w : ℤ) (i n : ℕ) :
    ladder w i n=w*i.factorial*(n.choose i:ℤ) := by
  rw [ladder,falling_at,Window.Difference.to_choose,mul_assoc]

theorem ladder_divides (w : ℤ) (i n : ℕ) : ladder w i i ∣ ladder w i n := by
  rw [ladder_form,ladder_form,Nat.choose_self,Nat.cast_one,mul_one]
  exact dvd_mul_right _ _

theorem ladder_step (w : ℤ) (i n : ℕ) :
    ladder w (i+1) n=ladder w i n*((n:ℤ)-i) := by
  simp only [ladder,falling,eval_mul,eval_sub,eval_X,eval_C]
  ring

-- With a fixed modulus, divisibility at the next e+1 consecutive rows
-- suffices for a normalized polynomial of residual degree e.
theorem propagate (b : ℕ) (w : ℤ) (e i : ℕ) (P : ℤ[X])
    (nz : P.map red ≠ 0) (deg : (P.map red).natDegree=e)
    (seen : ∀ n, i ≤ n → n ≤ i+e → (2:ℤ)^b ∣ ladder w i n * P.eval (n:ℤ)) :
    ∀ n, i ≤ n → (2:ℤ)^b ∣ ladder w i n * P.eval (n:ℤ) := by
  induction e generalizing i P with
  | zero =>
    have d := remove_odd (constant_odd P nz deg i) (seen i le_rfl (by omega))
    exact fun n _ => dvd_mul_of_dvd_left (dvd_trans d (ladder_divides w i n)) _
  | succ e ih =>
    obtain ⟨Q,eq,nq,dq⟩ := peel P deg i
    have at_i (n : ℕ) : (2:ℤ)^b ∣ ladder w i n * P.eval (i:ℤ) :=
      dvd_trans (seen i le_rfl (by omega)) (mul_dvd_mul_right (ladder_divides _ _ n) _)
    have change (n : ℕ) :
        ladder w i n * P.eval (n:ℤ) - ladder w i n * P.eval (i:ℤ) =
        ladder w (i+1) n * Q.eval (n:ℤ) := by
      have h := congrArg (Polynomial.eval (n:ℤ)) eq
      rw [eval_sub,eval_C,eval_mul,eval_sub,eval_X,eval_C] at h
      rw [←mul_sub,h,ladder_step,mul_assoc]
    have recurs := ih (i+1) Q nq dq (by
      intro n lo hi
      rw [←change]
      exact dvd_sub (seen n (by omega) (by omega)) (at_i n))
    intro n lo
    rcases lo.eq_or_lt with rfl|lt
    · exact at_i _
    · have h := recurs n lt
      rw [← change] at h
      simpa only [sub_add_cancel] using dvd_add h (at_i n)

theorem finite_test (b : ℕ) (w : ℤ) (P : ℤ[X]) (nz : P.map red ≠ 0)
    (seen : ∀ n≤(P.map red).natDegree, (2:ℤ)^b ∣ w * P.eval (n:ℤ)) (n : ℕ) :
    (2:ℤ)^b ∣ w * P.eval (n:ℤ) := by
  have h := propagate b w _ 0 P nz rfl (by
    intro m _ hi
    simpa [ladder,falling] using seen m (by simpa using hi)) n (by omega)
  simpa [ladder,falling] using h

end Window.Delay
