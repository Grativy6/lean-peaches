import GridPrice
namespace Window.Scale
open Finset Window.Turn Window.EvenRoot

def changeBy (f : ℕ → ℤ) (i : ℕ) := f (i+1)-f i

def Stops : ℕ → (ℕ → ℤ) → Prop
  | 0,f => ∀ n, changeBy f n=0
  | d+1,f => Stops d (changeBy f)

theorem constant_stops (a : ℤ) (d : ℕ) : Stops d (fun _ => a) := by
  induction d generalizing a with
  | zero => simp [Stops,changeBy]
  | succ d ih =>
    rw [Stops]
    rw [show changeBy (fun _ => a)=(fun _ => 0) by funext n;simp [changeBy]]
    exact ih 0

theorem sum_stops {f g : ℕ → ℤ} {d : ℕ} (u : Stops d f) (v : Stops d g) :
    Stops d (fun n => f n+g n) := by
  induction d generalizing f g with
  | zero =>
    intro n
    have x := u n
    have y := v n
    unfold changeBy at *
    dsimp only
    omega
  | succ d ih =>
    rw [Stops]
    have a : changeBy (fun n => f n+g n)=fun n => changeBy f n+changeBy g n := by
      funext n;unfold changeBy;ring
    rw [a]
    exact ih u v

theorem linear_stops {f : ℕ → ℤ} {d : ℕ} (c : ℤ) (ok : Stops d f) :
    Stops (d+1) (fun i : ℕ => (2*(i:ℤ)+c)*f i) := by
  induction d generalizing f c with
  | zero =>
    rw [Stops,Stops]
    intro n
    have a := ok n
    have b := ok (n+1)
    unfold changeBy at *
    dsimp only
    rw [sub_eq_zero.mp b,sub_eq_zero.mp a]
    push_cast;ring
  | succ d ih =>
    rw [Stops]
    have eq : changeBy (fun i : ℕ => (2*(i:ℤ)+c)*f i) =
        fun i : ℕ => (2*(i:ℤ)+(c+2))*changeBy f i+(f i+f i) := by
      funext i
      unfold changeBy
      push_cast
      ring
    rw [eq]
    exact sum_stops (ih (c+2) ok) (sum_stops ok ok)

theorem peel (d : ℕ) (u : ℕ → ℤ) (x : ℤ) :
    form (d+1) u x=x*form d u x+u (d+1) := by
  rw [form,sum_range_succ,Nat.sub_self,pow_zero,mul_one,form,mul_sum]
  apply congrArg (· + u (d+1))
  apply sum_congr rfl
  intro i it
  have a := mem_range.mp it
  rw [show d+1-i=d-i+1 by omega,pow_succ]
  ring

theorem stops (d : ℕ) (u : ℕ → ℤ) (c : ℤ) :
    Stops d (fun i : ℕ => form d u (2*(i:ℤ)+c)) := by
  induction d with
  | zero =>
    intro n
    simp [changeBy,form]
  | succ d ih =>
    simp only [peel]
    exact sum_stops (linear_stops _ ih) (constant_stops _ _)

-- This is an arithmetic progression test. N may be much larger than d.
theorem propagate {d : ℕ} {f : ℕ → ℤ} (h : Stops d f) (g a : ℤ)
    (start : ∀ i≤d, g ∣ f i-a) (n : ℕ) : g ∣ f n-a := by
  induction d generalizing f a n with
  | zero =>
    induction n with
    | zero => exact start _ le_rfl
    | succ n ih =>
      have u := h n
      rw [changeBy,sub_eq_zero] at u
      rwa [u]
  | succ d ih =>
    have small (i : ℕ) (l : i≤d) : g ∣ changeBy f i-0 := by
      rw [changeBy,sub_zero,←sub_sub_sub_cancel_right (f (i+1)) (f i) a]
      exact dvd_sub (start _ (by omega)) (start _ (by omega))
    induction n with
    | zero => exact start _ (by omega)
    | succ n iy =>
      have z := ih h 0 small n
      rw [sub_zero,changeBy] at z
      simpa only [sub_add_sub_cancel] using dvd_add z iy

def row (m n : ℕ) := H m (shift (2*m) n)

theorem row_iff (m : ℕ) (g a : ℤ) :
    (∀ n, g ∣ row m n-a) ↔ ∀ n≤m, g ∣ row m n-a := by
  refine ⟨fun h n _ => h n,fun h n => ?_⟩
  have e : row m=fun i : ℕ => form m (coeffRoot m) (2*(i:ℤ)+(3-(2*m:ℕ):ℤ)) := by
    funext i
    unfold row H shift
    congr 1
    ring
  exact propagate (f:=row m) (d:=m) (by rw [e];exact stops _ _ _) _ _ h n

end Window.Scale
