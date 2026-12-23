import TwoRows
namespace Window.EvenRoot
open Finset Window.Turn

-- Leading coefficients come first. To avoid rationals, store the
-- coefficient at depth i multiplied by 4^i. Every positive-depth
-- entry is even, which pays for division by two at the next step.
def mix (f : ℕ → ℤ) (j : ℕ) :=
  ∑ i ∈ range j, f (i+1)*f (j-i)

def fill (c : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, i => if i=0 then 1 else 0
  | j+1, i =>
    if i=j+1 then ((4:ℤ)^(j+1)*c (j+1)-mix (fill c j) j)/2
    else fill c j i

def conv (f : ℕ → ℤ) (j : ℕ) :=
  ∑ i ∈ range (j+1), f i*f (j-i)

theorem start_one (c : ℕ → ℤ) (m : ℕ) : fill c m 0=1 := by
  induction m with
  | zero => rfl
  | succ m ih => simpa [fill] using ih

theorem earlier (c : ℕ → ℤ) {i m : ℕ} (le : i ≤ m) :
    fill c (m+1) i=fill c m i := by rw [fill,ite_eq_right (by omega)]

theorem endpoints (f : ℕ → ℤ) (one : f 0=1) (j : ℕ) :
    conv f (j+1)=mix f j+2*f (j+1) := by
  rw [conv,sum_range_succ',sum_range_succ]
  simp only [Nat.add_sub_add_right,Nat.sub_self,Nat.sub_zero,one,mul_one,one_mul,mix]
  ring

theorem carry (c : ℕ → ℤ) (j : ℕ)
    (prev : ∀ i, 0 < i → i ≤ j → 2 ∣ fill c j i) :
    4 ∣ (4:ℤ)^(j+1)*c (j+1)-mix (fill c j) j := by
  have t : (4:ℤ) ∣ (4:ℤ)^(j+1) :=
    dvd_pow_self _ (by omega : j+1≠0)
  apply dvd_sub (dvd_mul_of_dvd_left t _)
  apply Finset.dvd_sum
  intro i hi
  have e := mem_range.mp hi
  exact mul_dvd_mul (prev (i+1) (by omega) (by omega)) (prev (j-i) (by omega) (by omega))

theorem even_terms (c : ℕ → ℤ) (j : ℕ) :
    ∀ i, 0 < i → i ≤ j → 2 ∣ fill c j i := by
  induction j with
  | zero => intros;omega
  | succ j ih =>
    intro i pos le
    by_cases e : i=j+1
    · rw [e,fill,ite_eq_left rfl]
      have := carry c j ih
      omega
    · rw [earlier c (by omega : i ≤ j)]
      exact ih _ pos (by omega)

theorem fitted {c : ℕ → ℤ} (one : c 0=1) (m : ℕ) :
    ∀ j≤m, conv (fill c m) j=4^j*c j := by
  induction m with
  | zero =>
    intro j l
    rw [show j=0 by omega,conv,one]
    simp [start_one]
  | succ m ih =>
    intro j l
    by_cases e : j=m+1
    · subst j
      rw [endpoints _ (start_one _ _)]
      have keep : mix (fill c (m+1)) m=mix (fill c m) m := by
        apply sum_congr rfl
        intro i t
        have h := mem_range.mp t
        rw [earlier c (by omega : i+1≤m),earlier c (by omega : m-i≤m)]
      rw [keep,fill,ite_eq_left rfl]
      have := carry c m (even_terms c m)
      omega
    rw [←ih _ (by omega : j≤m)]
    apply sum_congr rfl
    intro i t
    have h := mem_range.mp t
    rw [earlier c (by omega : i ≤ m),earlier c (by omega : j-i≤m)]

end Window.EvenRoot
