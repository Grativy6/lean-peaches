import clients.ListRow

/-! Executable natural-number arithmetic for a normalized list and a
zero-mass perturbation. The denominator belongs to the base and applies
to both. A block beginning at m uses addresses m+1 through m+n. -/
namespace CleanPeaches.SecondRow
open ListRow FiniteRadius

structure Lists where
  base : Data
  pos : Terms
  neg : Terms
  capQ : ℕ
  deriving Repr

namespace Lists

def ready (x : Lists) : Prop :=
  x.base.ready ∧ valid x.pos = true ∧ valid x.neg = true ∧
    mass x.pos = mass x.neg ∧ cap x.pos ≤ x.capQ ∧ cap x.neg ≤ x.capQ

instance (x : Lists) : Decidable x.ready := by unfold ready; infer_instance

def bend (a k : ℕ) := 100*(a^2+k+2)-2*a*(10000*k).sqrt

def numerator (a k pp pn qp qn : ℕ) :=
  100 * (gap (a^2*(pp+qp)+(k+1)*(pn+qp)) (a^2*(pn+qn)+(k+1)*(pp+qn)) +
    gap (pp+qn) (pn+qp)) + bend a k * gap qp qn

def charge (x : Lists) (a k : ℕ) :=
  numerator a k (amount x.base.positive k) (x.base.negativePart k)
    (amount x.pos k) (amount x.neg k)

def tick (x : Lists) (a scale k : ℕ) :=
  scale * x.charge a k / (100*x.base.den*a*k*(k+1)*(k+2)) + 1

def block (x : Lists) (a scale m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => block x a scale m n + tick x a scale (m+n+1)

theorem block_add (x : Lists) (a scale m n j : ℕ) :
    x.block a scale m (n+j) = x.block a scale m n + x.block a scale (m+n) j := by
  induction j with
  | zero => simp [block]
  | succ j ih => rw [← Nat.add_assoc,block,ih,block]; simp only [Nat.add_assoc]

theorem extend {x : Lists} {a scale n j r s : ℕ} (prev : x.block a scale 0 n = r)
    (next : x.block a scale n j = s) : x.block a scale 0 (n+j) = r+s := by
  rw [block_add,prev,Nat.zero_add,next]

end Lists
end CleanPeaches.SecondRow
