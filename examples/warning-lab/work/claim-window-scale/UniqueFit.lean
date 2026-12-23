import ExactScale
namespace Window.Scale
open Window.EvenRoot Window.Turn Finset

-- The candidate may use different coefficients. Only its leading
-- sign and the top m+1 places in its square are fixed.
def Fits (m s : ℕ) (f : ℕ → ℤ) :=
  f 0=s ∧ ∀ i≤m, conv f i=(s:ℤ)^2*coeff (2*m) i

theorem multiply (a : ℤ) (f : ℕ → ℤ) (i : ℕ) :
    conv (fun j => a*f j) i=a^2*conv f i := by
  unfold conv
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem same_head (f : ℕ → ℤ) (n : ℕ) :
    conv f (n+1)=mix f n+2*f 0*f (n+1) := by
  rw [conv,sum_range_succ',sum_range_succ]
  simp only [Nat.add_sub_add_right,Nat.sub_zero,Nat.sub_self,mix]
  ring

theorem square_unique {f g : ℕ → ℤ} {m : ℕ} (p : f 0≠0) (s : f 0=g 0)
    (fits : ∀ i≤m, conv f i=conv g i) : ∀ i≤m, f i=g i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro le
    cases i with
    | zero => exact s
    | succ n =>
      have e : mix f n=mix g n := by
        unfold mix
        apply sum_congr rfl
        intro i it
        have t := mem_range.mp it
        rw [ih (i+1) (by omega) (by omega),ih (n-i) (by omega) (by omega)]
      have h := fits (n+1) le
      rw [same_head,same_head,e,←s] at h
      exact mul_left_cancel₀ (mul_ne_zero (by decide) p) (add_left_cancel h)

theorem canonical {m s : ℕ} {f : ℕ → ℤ} (p : 0<s) (ok : Fits m s f) :
    ∀ i≤m, D m*f i=(s:ℤ)*coeffRoot m i := by
  apply square_unique (f:=fun i => D m*f i) (g:=fun i => (s:ℤ)*coeffRoot m i)
  · exact mul_ne_zero (positive_scale _).ne' (by rw [ok.1];positivity)
  · rw [top,ok.1,mul_comm]
  intro i l
  rw [multiply,multiply,ok.2 i l,fixed_product _ _ l]
  ring

def scaled (m s i : ℕ) := ((s:ℤ)*coeffRoot m i)/D m

theorem scaled_fit {m s : ℕ} (c : Clears m s) : Fits m s (scaled m s) := by
  constructor
  · rw [scaled,top,Int.mul_ediv_cancel _ (positive_scale _).ne']
  · intro i l
    apply mul_left_cancel₀ (pow_ne_zero 2 (positive_scale m).ne')
    rw [←multiply,mul_left_comm (D m^2),←fixed_product _ _ l,←multiply]
    unfold conv
    apply sum_congr rfl
    intro j jt
    have t := mem_range.mp jt
    have same (a : ℕ) (ha : a≤m) : D m*scaled m s a=(s:ℤ)*coeffRoot m a :=
      Int.mul_ediv_cancel' (c a ha)
    dsimp only
    rw [same j (by omega),same (i-j) (by omega)]

theorem any_fit_iff (m s : ℕ) (p : 0<s) :
    (∃ f, Fits m s f) ↔ needed m ∣ s := by
  rw [←clears_iff]
  exact ⟨fun ⟨_,ok⟩ i l => ⟨_,(canonical p ok i l).symm⟩,
    fun c => ⟨_,scaled_fit c⟩⟩

end Window.Scale
