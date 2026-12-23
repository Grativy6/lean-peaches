import RootGap
namespace Window.Turn
open Window.K Window.Warning

-- Integer-valued expansions on the odd input grid.
def product (t : ℤ) : ℕ → ℤ
  | 0 => 1
  | j+1 => (t-j)*product t j

theorem evaluate_product (n j : ℕ) :
    product (n:ℤ) j=(j.factorial:ℤ)*choose n j := by
  induction j with
  | zero => simp [product,choose]
  | succ j ih =>
    have a := congrArg (Nat.cast : ℕ → ℤ) (adjacent n j)
    push_cast at a
    rw [product,ih,Nat.factorial_succ]
    push_cast
    linear_combination -(j.factorial:ℤ)*a

def part (t : ℕ) (j : ℕ) := (choose t j:ℤ)

theorem second_expansion (t : ℕ) :
    value (2*t+1) second = 4*(9+2*part t 1+2*part t 2) := by
  have h := evaluate_product t 2
  have u : (t:ℤ)=(choose t 1:ℤ) := by simpa [product] using evaluate_product t 1
  norm_num [product,Nat.factorial] at h
  simp only [second,value,part]
  linear_combination 4*h+8*u

theorem fourth_expansion (t : ℕ) :
    value (2*t+1) fourth =
      64*(3081+220*part t 1+16*part t 2+12*part t 3+6*part t 4) := by
  have a : (t:ℤ)=(choose t 1:ℤ) := by simpa [product] using evaluate_product t 1
  have b := evaluate_product t 2
  have c := evaluate_product t 3
  have d := evaluate_product t 4
  norm_num [product,Nat.factorial] at b c d
  simp only [fourth,value,part]
  linear_combination (64*220)*a+(64*8)*b+(64*2)*c+16*d

theorem eighth_expansion (t : ℕ) :
    value (2*t+1) eighth =
      114688*(552711+121160*part t 1+28676*part t 2+8292*part t 3+2796*part t 4+
        1080*part t 5+630*part t 6+360*part t 7+90*part t 8) := by
  have a : (t:ℤ)=(choose t 1:ℤ) := by simpa [product] using evaluate_product t 1
  have b := evaluate_product t 2
  have c := evaluate_product t 3
  have d := evaluate_product t 4
  have e := evaluate_product t 5
  have f := evaluate_product t 6
  have g := evaluate_product t 7
  have h := evaluate_product t 8
  norm_num [product,Nat.factorial] at b c d e f g h
  simp only [eighth,value,part]
  linear_combination (114688*121160)*a+(114688*14338)*b+(114688*1382)*c+
    (57344*233)*d+(114688*9)*e+(14336*7)*f+8192*g+256*h

end Window.Turn
