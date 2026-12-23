import Coefficients
import BranchRoots
import Divisibility
import Neighbours
noncomputable section
namespace Window.Slots
open Polynomial Window.Settling Window.FiniteHits Window.Difference Window.K Window.Warning Finset

-- U is a threshold for the floor binary logarithm, B is the largest
-- output prefix needed to start the branch argument.
structure Paid (k B U : ℕ) : Prop where
  fee : cost k + B ≤ U
  spare : (16*k+38)*U + 3*(16*k+1) + allowance k < 27*((k-1)*U)

theorem Paid.later {k B U u : ℕ} (h : Paid k B U) (hk : 16≤k) (le : U≤u) :
    Paid k B u := by
  refine ⟨h.fee.trans le,?_⟩
  have p : 16*k+38 ≤ 27*(k-1) := by omega
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le le
  have e := Nat.mul_le_mul_right r p
  nlinarith only [e,h.spare]

theorem scale {k u v : ℕ} (hk : 16≤k) (pu : 0<u) (far : (k-1)*((k-1)*u) ≤ v) :
    ∃ t : ℕ, 7≤t ∧ k+1≤3*t ∧ 32*t*u ≤ v ∧ v+1 ≤ 37*t*u := by
  let t := v/(32*u)
  have p : 0<32*u := by omega
  have le : 32*t*u ≤ v := by
    rw [Nat.mul_assoc,Nat.mul_left_comm]
    exact Nat.div_mul_le_self _ _
  have next : v < (t+1)*(32*u) :=
    lt_of_not_ge fun hi => (Nat.lt_succ_self t).not_ge ((Nat.le_div_iff_mul_le p).mpr hi)
  have less : (k-1)*(k-1) < (t+1)*32 := by
    have e := far.trans_lt next
    rw [←Nat.mul_assoc,←Nat.mul_assoc] at e
    exact Nat.lt_of_mul_lt_mul_right e
  have near : 15*(k-1) ≤ (k-1)*(k-1) := Nat.mul_le_mul_right _ (by omega)
  have seven : 7≤t := by omega
  refine ⟨t,seven,by omega,le,?_⟩
  have e := Nat.mul_le_mul_right u (by omega : (t+1)*32 ≤ 37*t)
  rw [Nat.mul_assoc (t+1)] at e
  exact next.trans_le e

theorem bill {k t u v B : ℕ} (pay : Paid k B u) (pt : 0<t) (up : v+1 ≤ 37*t*u) :
    (16*k+1)*t*(u+3)+allowance k*t+(v+1) < 27*t*((k-1)*u) := by
  have e := Nat.mul_lt_mul_of_pos_right pay.spare pt
  nlinarith only [up,e]

theorem final_cost {k t u v : ℕ} (hk : 0<k) (pt : 0<t)
    (fee : cost k≤u) (lo : 32*t*u≤v) :
    27*t*((k-1)*u)+cost k ≤ k*v := by
  have e := Nat.mul_le_mul_left k lo
  have p := Nat.le_mul_of_pos_left u pt
  have f := congrArg (fun r => r*t*u) (Nat.sub_add_cancel (by omega : 1≤k))
  nlinarith only [fee,e,p,f,Nat.zero_le ((k-1)*t*u)]

-- A witness is available for any actual set of k distinct binary roots.
theorem no_far_pair {T : Type} [CommRing T] [IsDomain T] [CharZero T]
    {k B x z : ℕ} {R : Finset T} (hk : 16≤k)
    (full : R.card=k) (zeros : Zeros (cleared k) R)
    (hx : Extra x k) (hz : Extra z k) (pay : Paid k B x.log2)
    (close : (2:ℤ)^((k-1)*x.log2) ∣ (z:ℤ)-x)
    (far : (k-1)*((k-1)*x.log2) ≤ z.log2) : False := by
  obtain ⟨lt,b,e⟩ := (power_iff _ _).mp hx
  have out : (cleared k).eval (x:ℤ) ≠ 0 := by
    rw [cleared_at,e]
    exact mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero k) (by positivity)
  have pk : 0<k := by omega
  have fee : cost k≤x.log2 := le_trans (Nat.le_add_right _ B) pay.fee
  have pu : 0<x.log2 := (show 0<cost k by unfold cost;positivity).trans_le fee
  obtain ⟨t,seven,high,lo,up⟩ := scale hk pu far
  have pt : 0<t := by omega
  obtain ⟨A,Q,sa,sb,ne,diag⟩ := make k t pk pt
  have small : (16*k+1)*t < (R.card-1)*(32*t) := by
    rw [full,←Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by omega) pt
  have room : 2*((16*k+1)*t) < R.card*(32*t-1)+(2*t+k+1) := by
    rw [full]
    exact (scale_room (by omega : 3≤k) pt).2
  obtain ⟨r,le,n⟩ := witness zeros (by omega) diag ne sa.deg sb.deg small room x z out
  have cut : 27*t*((k-1)*x.log2) ≤ ((k-1)*x.log2)*(32*t-r) := by
    rw [Nat.mul_comm (27*t)]
    exact Nat.mul_le_mul_left _ (by omega)
  have dv := binary_divides diag x z r (27*t*((k-1)*x.log2)) _
    (hit_size hz (final_cost pk pt fee lo)) close cut
  have u := value_size sa sb x z r (by omega)
  exact (Nat.pow_lt_pow_right (by decide : 1<2) (bill pay pt up)).not_ge
    ((absolute_floor n dv).trans u)

end Window.Slots
