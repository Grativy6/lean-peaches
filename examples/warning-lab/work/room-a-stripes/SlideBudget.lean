import ClearSamples
import RootDensity

noncomputable section
namespace Stripes.Slide
open Density Phase Frequency

variable {b m l R H J e z n g v : ℕ}

def tests (b : ℕ) := max 2 (3*b)
def allowance (b : ℕ) := (tests b-1)*b

/-- All the bounds here are on ordinary integers. They do not
    involve an assumption on the next address or the distribution. -/
structure Sizes (b m l R H J e z n g v : ℕ) : Prop where
  width : 3*l ≤ m
  cap : R=m+l+1
  cost : H=(n+2)*m
  limit : J=H+R
  depth : z+l+3*e=m
  many : n=tests b
  high : 2*J < 2^g
  paid : v=b+1+g*b
  lower : b+1+g*b+2*g ≤ e
  old : 1+(b+1)*horizon b ≤ e
  slope : slopeOrder b < (e:ℤ)
  large : 100 ≤ e
  enough : 100*e ≤ m

theorem twice (sizes : Sizes b m l R H J e z n g v) :
    2*m ≤ H ∧ H = n*m+2*m := by
  rw [sizes.cost,add_mul]
  omega

theorem space_budget (sizes : Sizes b m l R H J e z n g v) :
    b*(R+l+5)+1+3*e ≤ z*n := by
  obtain ⟨width,cap,_,_,depth,many,_,_,_,_,_,large,enough⟩ := sizes
  rw [many,tests]
  by_cases pos : b=0
  · subst b
    simp
    omega
  have cost : R+l+5+(1+3*e) ≤ z*3 := by omega
  have scale := Nat.mul_le_mul_left b cost
  have add := Nat.mul_le_mul_right (1+3*e) (by omega : 1 ≤ b)
  apply le_trans _ (Nat.mul_le_mul_left z (le_max_right 2 (3*b)))
  nlinarith only [add,scale]

theorem to_budget (sizes : Sizes b m l R H J e z n g v) :
    Budget b m l R J H e z n := by
  have hn : 1<n := by rw [sizes.many,tests];omega
  have rich := space_budget sizes
  obtain ⟨twiceH,value⟩ := twice sizes
  obtain ⟨width,cap,cost,limit,depth,_,high,_,lower,_,slope,large,enough⟩ := sizes
  have higher := high.trans_le (Nat.pow_le_pow_right (by decide) (by omega : g ≤ e))
  have samples : z*n+n*l ≤ H := by
    rw [mul_comm z,← mul_add]
    exact le_trans (Nat.mul_le_mul_left _ (by omega : z+l ≤ m)) (by omega)
  exact ⟨by omega,by omega,by omega,by omega,by omega,hn,samples,rich,by omega,by omega⟩

theorem to_depth (sizes : Sizes b m l R H J e z n g v) :
    Depth b m l R H e z (m-e) (m-2*e) (2*m-6*e) := by
  have big := (twice sizes).1
  have cheap : horizon b ≤ e := by
    have := Nat.mul_le_mul_right (horizon b) (show 1 ≤ b+1 by omega)
    have := sizes.old
    omega
  obtain ⟨width,cap,_,_,depth,_,_,_,_,old,_,large,enough⟩ := sizes
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem to_spacing (sizes : Sizes b m l R H J e z n g v) :
    Spacing b m R J H e g v := by
  have big := (twice sizes).1
  obtain ⟨width,cap,_,limit,_,_,high,paid,lower,_,_,large,enough⟩ := sizes
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega⟩

theorem direct_bound {s c D : ℕ} (sizes : Sizes b m l R H J e z n g v)
    (rule : Scale b s c D m) (small : b < 2^m) (same : s=g) :
    (failures b m l).card ≤ allowance b := by
  have top (t : ℕ) (low : t ≤ 2^l) : row b m t < 2^R := by
    rw [sizes.cap,pow_succ,pow_add,row]
    have first := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right m l)
    rw [pow_add] at first
    have := Nat.mul_le_mul_left (2^m) low
    omega
  have high := sizes.high
  rw [← same] at high
  rw [allowance,← sizes.many]
  exact finite_bound rule small top (by omega)
    (by have := sizes.limit;omega) (to_budget sizes) (to_depth sizes) (to_spacing sizes)

end Stripes.Slide
