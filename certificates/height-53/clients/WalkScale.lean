import clients.Deviation

/-! Exact dilation of the smoothed Mellin reading. A walk drawn on
blocks of b consecutive addresses has the same reading at bN as the
original walk at N. This part needs no information about any zeros. -/
noncomputable section
namespace CleanPeaches.WalkScale
open Smoothed Pulse Complex Finset MeasureTheory

def key (s : ℂ) (N d : ℕ) := prim s ((d:ℝ)/N) 1

def value (s : ℂ) (N : ℕ) (f : ℕ → ℝ) :=
  ∑ i ∈ range N, (f i:ℂ)*(key s N i - key s N (i+1))

theorem key_eq {N : ℕ} (p : 0 < N) (s : ℂ) (d : ℕ) :
    key s N d = (N:ℂ)^s * prim s d (1/(N:ℝ)) := by
  let u := 1/(N:ℝ)
  have pos : (0:ℝ) < N := by positivity
  have eq : (∫ x in (0:ℝ)..u, probe s (d/N) (N*x)) =
      (N:ℂ)^(s-1) * prim s d u := by
    rw [prim, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only [probe,wave]
    rw [show ((d:ℝ)/N)*(N*x) = d*x by field_simp]
    rw [ofReal_mul,ofReal_mul_cpow pos.le,ofReal_natCast]
    ring
  have nz : (N:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  rw [intervalIntegral.integral_comp_mul_left (probe s (d/N)) pos.ne',
    mul_zero,show (N:ℝ)*u = 1 by dsimp [u];field_simp, Complex.real_smul,
    ofReal_inv,ofReal_natCast,cpow_sub _ _ nz,cpow_one] at eq
  unfold key prim
  unfold prim at eq
  field_simp at eq
  exact eq

theorem key_mul {b : ℕ} (bp : 0 < b) (s : ℂ) (N i : ℕ) :
    key s (b*N) (b*i) = key s N i := by
  rw [key,key,Nat.cast_mul,Nat.cast_mul,mul_div_mul_left _ _ (by positivity)]

theorem duplicate {b : ℕ} (bp : 0 < b) (s : ℂ) (N : ℕ) (f : ℕ → ℝ) :
    value s (b*N) (fun d ↦ f (d/b)) = value s N f := by
  let g := key s (b*N)
  have chunk (i : ℕ) :
      (∑ j ∈ range b, (f ((b*i+j)/b):ℂ)*(g (b*i+j)-g (b*i+j+1))) =
        (f i:ℂ)*(key s N i-key s N (i+1)) := by
    have h (j : ℕ) (hj : j ∈ range b) : (b*i+j)/b = i := by
      rw [Nat.add_comm,Nat.add_mul_div_left _ _ bp,Nat.div_eq_of_lt (mem_range.mp hj),Nat.zero_add]
    have sum : ∑ j ∈ range b, (g (b*i+j)-g (b*i+j+1)) = g (b*i)-g (b*(i+1)) := by
      simpa only [Nat.add_zero,Nat.mul_succ,← Nat.add_assoc] using
        sum_range_sub' (fun j ↦ g (b*i+j)) b
    rw [sum_congr rfl (fun j hj ↦ by rw [h j hj] :
      ∀ j ∈ range b, (f ((b*i+j)/b):ℂ)*(g (b*i+j)-g (b*i+j+1)) =
        (f i:ℂ)*(g (b*i+j)-g (b*i+j+1))),← mul_sum,sum]
    unfold g
    rw [key_mul bp,key_mul bp]
  have upto (m : ℕ) :
      (∑ j ∈ range (b*m), (f (j/b):ℂ)*(g j-g (j+1))) =
        ∑ i ∈ range m, (f i:ℂ)*(key s N i-key s N (i+1)) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ,sum_range_add,ih,chunk,sum_range_succ]
  exact upto N

end CleanPeaches.WalkScale
