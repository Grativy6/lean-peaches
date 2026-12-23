import SuccessorRule
import ReflectRegular

noncomputable section
namespace Stripes.Lifted
open Center Density Frequency Finset Run Seeds Reentry Moments Window.Settling

variable {A a n b x y k l z e m q i j r C D W : ℕ} {β : ℤ}

open Reflection
variable {γ : ℤ} {b' C' D' W' : ℕ}

theorem Choice.reflect (c : Choice A b β x C D W) (other : WindowData A b' γ)
    (opposite : b%2≠b'%2) (le : γ ≤ β) :
    ∃ y, Choice A b' γ y C (atLevel C γ) (length C γ) ∧ Paired A W x y := by
  have rates := c.prices
  have late := other.prices c.large
  obtain ⟨y,large,pair⟩ := representatives A x (Reflection.precision A C D)
  have room : W ≤ Reflection.precision A C D := by unfold Reflection.precision;omega
  have reduced := pair.reduce room
  have parity : y%2=b'%2 := by
    have rem : (x+y)%2=(A-1)%2 :=
      reduced.reduce (by omega : 1 ≤ W)
    have even := c.data.even
    have := c.data.high
    have same := c.same
    omega
  obtain ⟨charge,move⟩ := reflected_orders (by have := c.data.high;omega)
    pair c.data.even c.inside large (by omega) (by omega) c.cost.symm (by omega)
  have base : Exact (w x A:ℚ) C := by
    rw [← c.cost,Run.cost,Nat.cast_add]
    exact weight c.reach
  have test := base.add (charge.of_le (by omega))
  rw [add_comm,sub_add_cancel] at test
  have equal : Run.cost y A=C := by
    have := (weight large).unique test
    unfold Run.cost
    omega
  have main := (move.of_le (by omega : (W:ℤ)-2 ≤ (C:ℤ)-D+2)).add c.high
  rw [sub_add_cancel] at main
  have short := (other.low_bits parity).mp (main.of_le (by omega))
  have smaller : length C γ ≤ W := by
    have := c.depth
    unfold atLevel at this
    unfold length atLevel
    omega
  exact ⟨y,⟨other,large,short,equal,rfl,rfl,main.of_le (by omega)⟩,reduced⟩

/-- Equal costs do not imply equal split depths. A change in the
    second order moves depth and required precision in opposite ways. -/
theorem compare (c : Choice A b β x C D W) (h : Choice A b' γ y C' D' W')
    (opposite : b%2≠b'%2) (le : γ ≤ β) :
    C=C' ∧ D ≤ D' ∧ D+W=D'+W' ∧ Paired A W' x y := by
  obtain ⟨z,alt,pair⟩ := c.reflect h.data opposite le
  have ⟨eq,_,_,same⟩ := h.unique alt
  have prices := c.prices
  have later := h.prices
  have depth : D ≤ D' := by
    rw [c.depth,h.depth,eq,atLevel,atLevel]
    omega
  have sum : D+W=D'+W' := by omega
  have step := pair.reduce (by omega : W' ≤ W)
  refine ⟨eq.symm,depth,sum,?_⟩
  exact (Nat.ModEq.add_left x (show y ≡ z [MOD 2^W'] from same.symm)).trans step

theorem WindowData.pair (first : WindowData A b β) (last : WindowData A b' γ)
    (opposite : b%2≠b'%2) (le : γ ≤ β) :
    ∃ C D W D' W' x y, Row A b β x C D W ∧ Row A b' γ y C D' W' ∧
      D ≤ D' ∧ D+W=D'+W' ∧ Paired A W' x y := by
  obtain ⟨_,_,_,_,r⟩ := first.classify
  obtain ⟨_,_,_,_,s⟩ := last.classify
  obtain ⟨eq,bound,sum,pair⟩ := compare r.toChoice s.toChoice opposite le
  subst_vars
  exact ⟨_,_,_,_,_,_,_,r,s,bound,sum,pair⟩

end Stripes.Lifted
