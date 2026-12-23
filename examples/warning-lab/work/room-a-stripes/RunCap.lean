import RunDepth

noncomputable section
namespace Stripes.Run
open Polynomial Center Density Frequency Flow Seeds Window.Settling

variable {a n p k d i : ℕ}

theorem first_zero (k : ℕ) : symbol k 0 1=0 := by
  have view : Exhibits (onDisk 0 1 (segment k 1)) 0 1 := by
    refine ⟨X-C (2*k:ℤ)*X-1,?_⟩
    simp [onDisk,segment,base,w,sub_comp,add_comp,mul_comp]
    ring
  have count := Moments.fixed_index (by decide : 0 < 2^1) (by decide : tri 1 ≤ 1) k
  rw [(unit_layer view).degree,show samples 1 0 1=1 by decide] at count
  omega

theorem stay_left (old : 4 ≤ n) (lo : a < 2^n) (le : n ≤ d) (k : ℕ) :
    symbol k a d ≤ symbol k a n := by
  induction d,le using Nat.le_induction with
  | base => exact le_rfl
  | succ d after ih =>
    have bound := lo.trans_le (Nat.pow_le_pow_right (by decide) after)
    have := balance k bound
    have := positive_right bound (old.trans after) k
    omega

/-- The right addresses 6 and 10 are on the edge of the triangular
    bound. The smaller index of their parent saves one extra digit. -/
theorem edge (lo : 2 < 2^d) (room : tri d+2 < 2+2^d)
    (cap : symbol k 2 d ≤ 1) : symbol k 2 (d+1) ≤ 1 := by
  have live : symbol k (2+2^d) (d+1) ≠ 0 := by
    intro zero
    have low : 2+2^d < 2^(d+1) := by rw [pow_succ];omega
    have paid := charge low ((symbol_zero low).mp zero)
    have earlier := (growth k lo).2
    have eq := symbol_eq (k:=k) lo
    have small : surplus k 2 d ≤ 1 := by
      unfold samples at eq
      unfold surplus
      split at eq <;> omega
    have next := (budget k lo).2.2
    split at next <;> omega
  have := balance k lo
  omega

theorem at_two (k : ℕ) (lo : 2 ≤ d) : symbol k 2 d ≤ 1 := by
  have base : symbol k 2 2 ≤ 1 := by
    have h := balance k (by decide : 0 < 2^1)
    rw [first_zero] at h
    norm_num at h
    omega
  have next := edge (by decide : 2 < 2^2) (by decide) base
  rcases (show d=2 ∨ d=3 ∨ 4 ≤ d by omega) with rfl|rfl|late
  · exact base
  · exact next
  · exact (stay_left le_rfl (by decide) late k).trans
      (edge (by decide : 2 < 2^3) (by decide) next)

theorem Shape.early (g : Shape a n p) (le : d ≤ n) (old : 4 ≤ d) :
    ¬Seed k a d := by
  intro seed
  have dEq := (g.position (locate old seed)).1
  exact (g.mature k).not_ge (dEq ▸ le)

/-- Each extra leading one is reached before the preceding address
    could possibly have sent an index three to its right child. -/
theorem Shape.first (g : Shape a n p) (k : ℕ) : symbol k a n ≤ 2 := by
  have gap := g.gap
  have len := g.length
  induction n,len using Nat.le_induction generalizing a with
  | base =>
    have eq := g.form
    rw [pow_succ] at eq
    have big := Nat.pow_le_pow_right (by decide : 0<2) gap
    have := balance k (by omega : 2 < 2^p)
    have := at_two k (by omega : 2 ≤ p)
    rw [show a=2+2^p by omega]
    change symbol k (2+2^p) (p+1) ≤ 2
    omega
  | succ n after ih =>
    let x := a-2^n
    have eq := g.form
    rw [pow_succ] at eq
    have head := Nat.pow_le_pow_right (by decide : 0<2) (by omega : p ≤ n)
    have prev : Shape x n p := ⟨gap,after,by unfold x;omega⟩
    have cap := ih prev
    have old : 4 ≤ n := by omega
    have next := (last_two le_rfl prev.size.2.1 old cap (prev.early le_rfl old)).2.1
    rwa [show x+2^n=a by unfold x;omega] at next

theorem Shape.depth_bound (g : Shape a n p) (lo : a < 2^d) : n ≤ d := by
  by_contra! past
  have le := Nat.pow_le_pow_right (by decide : 0<2) (show d+1 ≤ n by omega)
  have lt := Nat.pow_le_pow_right (by decide : 0<2) g.length
  rw [pow_succ] at le lt
  have := g.form
  omega

theorem Shape.cap (g : Shape a n p) (lo : a < 2^d) (k : ℕ) : symbol k a d ≤ 2 :=
  (stay_left (by have := g.gap; have := g.length;omega) g.size.2.1
    (g.depth_bound lo) k).trans (g.first k)

end Stripes.Run
