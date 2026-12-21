import OneClock

/- Keep every possible history and the same two clocks. Weight each
   message by one of two positive integers, according to whether the
   last request changed. Any rational fraction strictly between zero
   and one can be encoded in these weights. -/
namespace Freedom
open Pascal Arrival

def weighted (a : Fin 2) (n u v : Nat) :=
  tally n fun w => if since a w=n then u else v

theorem last_change (a : Fin 2) (n u v : Nat) :
    weighted a (n+1) u v = 2^n*(u+v) := by
  rw [weighted,tally]
  refine (split_at a _ (x:=2^n*v) (y:=2^n*u) ?_ ?_).trans ?_
  · rw [← Pascal.all]
    apply Pascal.ext
    intro w h
    have := index a w
    simp [since,show since a w ≠ n+1 by omega]
  · intro b e
    rw [← Pascal.all]
    apply Pascal.ext
    intro w h
    simp [since,e,h]
  rw [Nat.mul_add]
  simp [Nat.add_comm]

theorem calibrate (a : Fin 2) (n m d : Nat) (low : 0<m) (high : m<d) :
    (∀ w, 0 < (if since a w=n+1 then m else d-m)) ∧
    weighted a (n+1) m (d-m) = 2^n*d ∧
    weighted a (n+1) m 0 = 2^n*m ∧
    weighted a (n+1) m 0*d = weighted a (n+1) m (d-m)*m := by
  rw [last_change,last_change,show m+(d-m)=d by omega,Nat.add_zero]
  refine ⟨?_,rfl,rfl,?_⟩
  · intro w
    split <;> omega
  simp [Nat.mul_assoc,Nat.mul_comm m d]

end Freedom
