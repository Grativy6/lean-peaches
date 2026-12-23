import NineRanges
noncomputable section
namespace Window.Witness
open Polynomial Window.K Window.Roots Window.Settling Window.FiniteHits Window.Slots

theorem stretched {t : ℕ} (pt : 0<t) :
    ∃ A B : ℤ[X], Box A (513*t) (2^(3428893*t)) ∧ Box B (513*t) (2^(3428893*t)) ∧
      (A≠0 ∨ B≠0) ∧ Diagonal (cleared 16) (64*t) A B := by
  let L := 3428892*t
  have pay : 2^(L+1) ≤ 2^(3428893*t) := Nat.pow_le_pow_right (by decide)
    (by unfold L;omega)
  have room : (513*t+1+L+(perStep 16+1)*(513*t+1)+2)*16*(64*t) <
      2*(L*(513*t+1)) := by
    rw [show perStep 16=11 by decide]
    unfold L
    nlinarith
  obtain ⟨A,B,p,q,ne,diag⟩ := tight_pair (by decide) rfl room
  exact ⟨A,B,p.widen le_rfl pay,q.widen le_rfl pay,ne,diag⟩

theorem wide_prices {u v t j : ℕ} (large : 1048572≤u) (six : 6≤t)
    (lower : 64*t*u ≤ v) (upper : v<(t+1)*(64*u)) (le : j≤2*t+17) :
    let b := 513*t*(u+3)+3428893*t+(v+1)+1
    b≤10*v ∧ b≤10*u*(64*t-j) := by
  intro b
  have h := Nat.mul_le_mul_right t large
  have c := Nat.mul_le_mul_right u six
  have e : 62*t-17≤64*t-j := by omega
  have r : (62*t-17)*u+17*u=62*t*u := by
    rw [←Nat.add_mul,Nat.sub_add_cancel (by omega)]
  unfold b
  constructor
  · nlinarith only [lower,h,six]
  · apply le_trans _ (Nat.mul_le_mul_left _ e)
    nlinarith only [upper,h,c,six,r]

theorem infinite_range {x y : ℕ} (hx : strong x) (hy : strong y)
    (near : (2:ℤ)^(10*x.log2) ∣ (y:ℤ)-x)
    (high : 384*x.log2≤y.log2) : False := by
  let t := y.log2/(64*x.log2)
  have large := late hx
  have pos : 0<64*x.log2 := by omega
  have six : 6≤t := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have lo : 64*t*x.log2 ≤ y.log2 := by
    rw [Nat.mul_assoc,Nat.mul_left_comm]
    exact Nat.div_mul_le_self _ _
  have hi : y.log2<(t+1)*(64*x.log2) := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self t)
  obtain ⟨A,B,p,q,ne,diag⟩ := stretched (by omega : 0<t)
  obtain ⟨R,sz,zeros⟩ := binary_roots 4
  have small : 513*t<(R.card-1)*(64*t) := by rw [sz];omega
  have room : 2*(513*t)<R.card*(64*t-1)+(2*t+17) := by rw [sz];omega
  obtain ⟨j,le,win⟩ := witness zeros (by omega) diag ne p.deg q.deg small room
    x y (nonzero_row _ _)
  obtain ⟨a,b⟩ := wide_prices large six lo hi le
  exact against hx hy near p q diag win a b

end Window.Witness
