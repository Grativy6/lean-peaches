import MixedShapes

namespace Mixed
open ExactCut

def ordinary (m : ℕ) := [1,m,3*m+1,4*m]
def inward (m : ℕ) := [1,m,3*m+1,2*m+1]
def reflected (m : ℕ) := [4*m,3*m+1,m,2*m]

def eight (m x : ℕ) :=
  [1,4*m,m,m,3*m+1,3*m+1,if x < 2*m then 2*m else 2*m+1,x]

variable {m x : ℕ}

theorem ordinary_shape (hm : 3 ≤ m) : Shape m 1 0 0 0 0 (ordinary m) := by
  classical
  constructor <;> simp (disch := omega) [ordinary,charge,low,high,ite_eq_right]

theorem inward_shape (hm : 3 ≤ m) : Shape m 0 1 0 0 0 (inward m) := by
  classical
  constructor <;> simp (disch := omega) [inward,charge,low,high,ite_eq_right]

theorem reflected_shape (hm : 3 ≤ m) : Shape m 0 0 1 0 0 (reflected m) := by
  classical
  constructor <;> simp (disch := omega) [reflected,charge,low,high,ite_eq_right]

theorem eight_low (hm : 3 ≤ m) (hx : low m x) : Shape m 0 0 0 1 0 (eight m x) := by
  classical
  unfold low at hx
  have h : x < 2*m := by omega
  constructor <;> simp (disch := omega) [eight,h,charge,low,high,ite_eq_right] <;>
    first | omega | exact ite_eq_right (by omega)

theorem eight_high (hm : 3 ≤ m) (hx : high m x) : Shape m 0 0 0 0 1 (eight m x) := by
  classical
  unfold high at hx
  have h : ¬ x < 2*m := by omega
  constructor <;> simp (disch := omega) [eight,h,charge,low,high,ite_eq_right]
  exact ite_eq_left hx

def times (xs : List ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => times xs n ++ xs

def clean (m i j k : ℕ) := times (ordinary m) i ++ times (inward m) j ++ times (reflected m) k

theorem clean_shape (hm : 3 ≤ m) (i j k : ℕ) : Shape m i j k 0 0 (clean m i j k) := by
  have a : Shape m i 0 0 0 0 (times (ordinary m) i) := by
    induction i with
    | zero => exact nil_shape _
    | succ i ih => exact ih.plus (ordinary_shape hm)
  have b : Shape m 0 j 0 0 0 (times (inward m) j) := by
    induction j with
    | zero => exact nil_shape _
    | succ j ih => exact ih.plus (inward_shape hm)
  have c : Shape m 0 0 k 0 0 (times (reflected m) k) := by
    induction k with
    | zero => exact nil_shape _
    | succ k ih => exact ih.plus (reflected_shape hm)
  simpa only [Nat.zero_add,Nat.add_zero,clean] using (a.plus b).plus c
end Mixed
