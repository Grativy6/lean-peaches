import BorrowBlock
import StopTicket

noncomputable section
namespace Stripes.BorrowTime
open Center Density Frequency Finset Run Seeds Reentry Moments Window.Settling Lifted Reflection

variable {A a n b x y k l z e m q i j r u t C D W : ℕ} {β : ℤ}

open Window.K
variable {E F : ℕ}

theorem early_order (p : Prefix A a n) (c : Choice A b β x C D W)
    (s : Stops A x E) :
    (n < E ↔ onset a ≤ n) ∧ C=A+fixedBorrows a+(E-onset a) ∧
    (n < E → (ways A (x%2^n)).factorization 2 = E+(onset a-4-fixedBorrows a)) := by
  have word := p.agree c.hit
  have bit := Nat.mod_lt x (by decide : 0<2)
  have split := delay_iff p bit word s
  have carry := total_borrows p bit word s
  have cost := c.cost
  unfold Run.cost at cost
  refine ⟨split,by omega,fun late => ?_⟩
  have := split.mp late
  have := balance p c s late
  have := early_bound a
  omega

theorem pair_time {b' D' W' : ℕ} {γ : ℤ} (p : Prefix A a n)
    (d : Choice A b' γ y C D' W')
    (pair : Paired A W' x y) (left : Stops A x E) (right : Stops A y F) :
    E=F := by
  have large := p.limits
  have endBound := right.before_end d
  exact synchronized (by omega) pair left right (by omega)

theorem complementary_words (p : Prefix A a n) (pair : Paired A W x y)
    (left : Stops A x E) (right : Stops A y E) (past : n ≤ W) (wait : n < E) :
    x%2^n+y%2^n=A-1 := by
  have l := left.first n (by have := p.old;omega) wait
  have r := right.first n (by have := p.old;omega) wait
  have low := p.limits.2.2.2.1
  have eq : (x+y)%2^n=(A-1)%2^n := pair.reduce past
  rw [Nat.mod_eq_of_lt (by omega : A-1 < 2^n),Nat.add_mod] at eq
  by_cases yes : x%2^n+y%2^n < 2^n
  · rwa [Nat.mod_eq_of_lt yes] at eq
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at eq
  omega

theorem together {b' D' W' : ℕ} {γ : ℤ} (p : Prefix A a n)
    (c : Choice A b β x C D W) (d : Choice A b' γ y C D' W')
    (pair : Paired A W' x y) :
    ∃ E, Stops A x E ∧ Stops A y E ∧
      (n < E ↔ onset a ≤ n) ∧ C=A+fixedBorrows a+(E-onset a) ∧
      (n < E → x%2^n+y%2^n=A-1 ∧
        (ways A (x%2^n)).factorization 2=E+(onset a-4-fixedBorrows a) ∧
        (ways A (y%2^n)).factorization 2=E+(onset a-4-fixedBorrows a)) := by
  obtain ⟨E,_,l⟩ := reaches c
  obtain ⟨F,_,r⟩ := reaches d
  have eq := pair_time p d pair l r
  subst F
  obtain ⟨hit,price,first⟩ := early_order p c l
  have := d.data.low
  have := d.prices
  have := d.large
  have := p.extra
  exact ⟨_,l,r,hit,price,fun late => ⟨complementary_words p pair l r (by omega) late,
    first late,(early_order p d r).2.2 late⟩⟩

end Stripes.BorrowTime
