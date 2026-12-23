import SieveFrame
noncomputable section
namespace Window.BlockPrice
open Window.PowerGap Window.FactorGap Window.Beyond Finset Window.K Window.Warning Window.Center

variable {s k n X Y N d : ℕ}

theorem allowance (s : ℕ) :
    capQ s < 2^bitsQ s ∧ capA s < 2^bitsA s := by
  rw [capQ,capA,width,bitsQ,bitsA,←pow_mul,←pow_mul,mul_comm 22,mul_comm 36,
      pow_add (2:ℕ) _ 3]
  exact ⟨by rw [mul_comm];exact Nat.mul_lt_mul_of_pos_left (by decide) (Nat.two_pow_pos _),
    Nat.pow_lt_pow_right (by decide) (by omega)⟩

theorem thickness (s : ℕ) : 16*(s+8)^4 ≤ width s^2 := by
  induction s with
  | zero => decide
  | succ s ih =>
    have b := Nat.pow_le_pow_left (by omega : 8*(s+1+8)≤9*(s+8)) 4
    rw [mul_pow,mul_pow] at b
    have e : width (s+1)=width s*2 := by unfold width;rw [show s+1+8=s+8+1 by omega,pow_succ]
    rw [e,mul_pow];omega

theorem numerical (s : ℕ) :
    36*(2*(9*(s+8)+1))^2*bitsQ s*bitsA s ≤ 4*262144*(width s)^2 := by
  let u := s+8
  have l : 2*(9*(s+8)+1)≤19*u := by unfold u;omega
  have i : bitsQ s≤23*u := by unfold bitsQ u;omega
  have j : bitsA s≤37*u := by unfold bitsA u;omega
  calc
    _ ≤ 36*(19*u)^2*(23*u)*(37*u) := Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l _)) i) j
    _ = (36*19^2*23*37)*u^4 := by ring
    _ ≤ 4*262144*16*u^4 := Nat.mul_le_mul_right _ (by decide)
    _ ≤ _ := by rw [mul_assoc (4*262144)];exact Nat.mul_le_mul_left _ (thickness s)

theorem fixed_cost (wide : width s^84≤k) :
    2*error s*(9*(capQ s*capA s)+capQ s) ≤ k := by
  have b := built s
  have p : 0<width s := by omega
  have fee : error s≤width s^20 := by
    apply le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right (width s^9) (Sieve.room s)) 2)
    change (width s * width s^9)^2 ≤ width s^20
    rw [←pow_succ',←pow_mul]
  have base : 9*(capQ s*capA s)+capQ s ≤ 40*width s^58 := by
    rw [capQ,capA,mul_assoc 4,←pow_add,show (22:ℕ)+36=58 from rfl]
    have := Nat.pow_le_pow_right p (by decide : 22≤58)
    omega
  calc
    _ ≤ 2*width s^20*(40*width s^58) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ fee) base
    _ = 80*width s^78 := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ (by omega : 80≤width s)).trans
      (by rw [←pow_succ'];exact (Nat.pow_le_pow_right p (by decide : 78+1≤84)).trans wide)

theorem variable_cost (small : 262144*Y≤width s^2*k) :
    2*error s*(9*(bitsQ s*(bitsA s*(2*Y/capQ s)))) ≤ k := by
  have b := built s
  have p : 0<width s := by omega
  apply Nat.le_of_mul_le_mul_right _ (show 0<capQ s by unfold capQ;positivity)
  calc
    _ = 18*error s*bitsQ s*bitsA s*((2*Y/capQ s)*capQ s) := by ring
    _ ≤ 18*error s*bitsQ s*bitsA s*(2*Y) :=
        Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
    _ = 36*(2*(9*(s+8)+1))^2*bitsQ s*bitsA s*(width s^18*Y) := by
      unfold error;ring
    _ ≤ (4*262144*(width s)^2)*(width s^18*Y) :=
      Nat.mul_le_mul_right _ (numerical s)
    _ = 4*width s^20*(262144*Y) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ small).trans_eq (by unfold capQ;ring)

theorem funded (wide : width s^84≤k) (hi : 262144*Y≤width s^2*k) :
    error s * invoice (capQ s) Y (capA s) (bitsQ s) (bitsA s) ≤ k := by
  have a := fixed_cost wide
  have b := variable_cost hi
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<2)
  unfold invoice
  exact le_trans (le_of_eq (by ring)) ((Nat.add_le_add a b).trans_eq (by ring))

end Window.BlockPrice
