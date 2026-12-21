import Selection

/- Walk a fixed number of positions at each step. -/
namespace Travel
open RingJob
open scoped Fin.NatCast
variable {h : ℕ} [NeZero h]

def visit (s : Fin h) (i : Fin h) : Fin h :=
  ((s.val*i.val : ℕ) : Fin h)

theorem step (s : Fin h) (i : ℕ) :
    ((s.val*(i+1) : ℕ) : Fin h) = s + ((s.val*i : ℕ) : Fin h) := by
  rw [Nat.mul_succ,Nat.add_comm,Nat.cast_add,Fin.natCast_eq_mk s.isLt]

theorem visited {w : Word h} {s : Fin h} (e : move w s=w) (i : ℕ) :
    w ((s.val*i : ℕ) : Fin h) = w 0 := by
  induction i with
  | zero => simp
  | succ i ih => rw [step];exact (congrFun e _).trans ih

end Travel
