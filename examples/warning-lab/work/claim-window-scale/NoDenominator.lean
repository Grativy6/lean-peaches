import PairedFactors
namespace Window.Scale
open Window.Turn Window.EvenRoot Finset

theorem double_change (f g : ℕ → ℤ) (i : ℕ) :
    4 ∣ conv (fun j => f j+2*g j) i-conv f i := by
  have e : conv (fun j => f j+2*g j) i =
      conv f i + 2*cross f g i + 2*cross g f i + 4*conv g i := by
    unfold conv cross
    rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [e,cross_symm g f]
  exact ⟨cross f g i+conv g i,by ring⟩

def half (m : ℕ) := falling (2*m) m
def liftTerm (m i : ℕ) := (coeffRoot m i-D m*half m i)/(2*D m)
def candidate (m i : ℕ) := half m i + 2*liftTerm m i

theorem first (m : ℕ) : candidate m 0=1 := by
  simp [candidate,liftTerm,half,first_falling,top]

theorem template_lift {m : ℕ} (even : m%2=0) (i : ℕ) :
    4 ∣ coeff (2*m) i-conv (candidate m) i := by
  have h : 4 ∣ coeff (2*m) i-conv (half m) i := template even i
  have e : 4 ∣ conv (candidate m) i - conv (half m) i :=
    double_change _ (liftTerm m) i
  omega

theorem fits_at {m i : ℕ} (h : ∃ z : ℤ, coeffRoot m i=D m*(half m i+2*z)) :
    coeffRoot m i=D m*candidate m i := by
  obtain ⟨z,e⟩ := h
  have l : liftTerm m i=z := by
    rw [liftTerm,e,show D m*(half m i+2*z)-D m*half m i=2*D m*z by ring]
    exact Int.mul_ediv_cancel_left z (mul_pos (by decide) (positive_scale m)).ne'
  rw [candidate,l,e]

theorem fit_all {m : ℕ} (even : m%2=0) (i : ℕ) (le : i≤m) :
    coeffRoot m i=D m*candidate m i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => rw [top,first,mul_one]
    | succ n =>
      have mixes : mix (coeffRoot m) n=D m^2*mix (candidate m) n := by
        unfold mix
        rw [mul_sum]
        apply sum_congr rfl
        intro j jt
        have h := mem_range.mp jt
        rw [ih (j+1) (by omega) (by omega),ih (n-j) (by omega) (by omega)]
        ring
      have h := fixed_product m (n+1) le
      rw [conv,sum_range_succ',sum_range_succ] at h
      simp only [Nat.add_sub_add_right,Nat.sub_zero,Nat.sub_self,top] at h
      unfold mix at mixes
      rw [mixes] at h
      obtain ⟨q,e⟩ := template_lift even (n+1)
      rw [endpoints _ (first _)] at e
      unfold mix at e
      apply fits_at
      refine ⟨liftTerm m (n+1)+q,?_⟩
      apply mul_left_cancel₀ (mul_pos (by decide : (0:ℤ)<2) (positive_scale m)).ne'
      change _=2*D m*(D m*(half m (n+1)+2*(liftTerm m (n+1)+q)))
      have step : candidate m (n+1)=half m (n+1)+2*liftTerm m (n+1) := rfl
      rw [step] at e
      linear_combination h + D m^2*e

theorem even_case {m : ℕ} (even : m%2=0) : Clears m 1 := by
  intro i le
  rw [Nat.cast_one,one_mul]
  exact ⟨_,fit_all even i le⟩

end Window.Scale
