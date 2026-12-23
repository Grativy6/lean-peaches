import NineSwaps
import Mathlib.Tactic

namespace Window.Turn
open Finset Window.K Window.Warning

-- The coefficient at index i is paired with X^(j-i).
-- k sets the origin, j counts terms already built.
def offset (k j : ℕ) : ℤ := (k:ℤ)-3-2*j

def falling (k : ℕ) : ℕ → ℕ → ℤ
  | 0, i => if i=0 then 1 else 0
  | _+1, 0 => 1
  | j+1, i+1 => falling k j (i+1) + offset k j * falling k j i

def terms (k : ℕ) : ℕ → ℕ → ℤ
  | 0, i => if i=0 then 1 else 0
  | _+1, 0 => 1
  | j+1, i+1 => falling k (j+1) (i+1) + 2*((j:ℤ)+1)*terms k j i

def form (j : ℕ) (f : ℕ → ℤ) (x : ℤ) :=
  ∑ i ∈ range (j+1), f i*x^(j-i)

def shift (k n : ℕ) : ℤ := 2*(n:ℤ)-k+3
def norm (k : ℕ) : ℤ := 2^k*k.factorial
def coeff (k : ℕ) := terms k k
def poly (k : ℕ) := form k (coeff k)

theorem first_falling (k j : ℕ) : falling k j 0=1 := by cases j <;> rfl
theorem first_term (k j : ℕ) : terms k j 0=1 := by cases j <;> rfl

theorem falling_end (k j i : ℕ) (h : j < i) : falling k j i=0 := by
  induction j generalizing i with
  | zero => simp [falling,h.ne']
  | succ j ih =>
    cases i with
    | zero => omega
    | succ i => rw [falling,ih _ (by omega),ih i (by omega)];ring

theorem terms_end (k j i : ℕ) (h : j < i) : terms k j i=0 := by
  induction j generalizing i with
  | zero => simp [terms,h.ne']
  | succ j ih =>
    cases i with
    | zero => omega
    | succ i => rw [terms,falling_end _ _ _ h,ih _ (by omega)];ring

-- Split off the new column. A vanished last entry permits a
-- factor X to be pulled out of the old column.
theorem add_column (j : ℕ) (f g h : ℕ → ℤ) (x c : ℤ)
    (top : h 0=f 0) (next : ∀ i, h (i+1)=f (i+1)+c*g i) :
    form (j+1) h x=form (j+1) f x+c*form j g x := by
  rw [form,form,form,sum_range_succ',sum_range_succ' (fun i => f i*x^(j+1-i)),
    top,mul_sum,add_right_comm,←sum_add_distrib]
  apply congrArg (· + f 0*x^(j+1-0))
  exact sum_congr rfl (fun i _ => by rw [next,Nat.add_sub_add_right];ring)

theorem slide (j : ℕ) (f : ℕ → ℤ) (x : ℤ) (last : f (j+1)=0) :
    form (j+1) f x=x*form j f x := by
  rw [form,sum_range_succ,last,zero_mul,add_zero,form,mul_sum]
  apply sum_congr rfl
  intro i h
  have := mem_range.mp h
  rw [show j+1-i=j-i+1 by omega,pow_succ]
  ring

theorem falling_step (k j : ℕ) (x : ℤ) :
    form (j+1) (falling k (j+1)) x=(x+offset k j)*form j (falling k j) x := by
  rw [add_column j (falling k j) (falling k j) _ _ (offset k j) (by simp [first_falling])
    (fun _ => by rw [falling]),slide _ _ _ (falling_end _ _ _ (by omega)),add_mul]

theorem term_step (k j : ℕ) (x : ℤ) :
    form (j+1) (terms k (j+1)) x=
      form (j+1) (falling k (j+1)) x+2*((j:ℤ)+1)*form j (terms k j) x :=
  add_column _ _ _ _ _ _ rfl fun _ => by rw [terms]

end Window.Turn
