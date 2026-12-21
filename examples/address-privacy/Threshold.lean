import CyclePrice

/- With q+1 labels and q+1 turns, each extra slot beyond the
   previous square or double square is accounted for exactly. -/
namespace Threshold
open Compact Shared Meter
variable {m q b : Nat}

theorem square (q : Nat) : Compact.length (q+1) q = q*q + (q+1) := by
  rw [Compact.length,Nat.add_sub_cancel,Nat.succ_mul q,Nat.add_assoc]

theorem double (q : Nat) : price (q+1) q = 2*(q*q)+(q+1) := by
  rw [price,Nat.add_sub_cancel,Nat.mul_left_comm]

theorem remainder (m : Nat) :
    let k := 2^m+1
    Compact.length k (2^m) = 2^(m+m)+k ∧
    price k (2^m) = 2^(m+m+1)+k := by
  dsimp only
  rw [square,double,Nat.pow_succ,Nat.pow_add,Nat.mul_comm _ 2]
  exact ⟨rfl,rfl⟩

theorem between (p : 1≤m) : 2^m+1 ≤ 2^(m+m) := by
  have v := Nat.pow_le_pow_right (n:=2) (by decide) (show m+1≤m+m by omega)
  have h := Nat.pow_le_pow_right (n:=2) (by decide) p
  rw [Nat.pow_succ] at v
  omega

theorem bits {r k : Nat} (p : 0<k) (l : k ≤ 2^r) :
    2^r+k ≤ 2^b ↔ r+1 ≤ b := by
  constructor
  · intro h
    apply Nat.le_of_not_gt
    intro fail
    have v := Nat.pow_le_pow_right (n:=2) (by decide) (show b≤r by omega)
    omega
  · intro u
    have v := Nat.pow_le_pow_right (n:=2) (by decide) u
    rw [Nat.pow_succ] at v
    omega

theorem local_layout (p : 1≤m) (b : Nat) :
    (∃ D : Device (2^m+1) (2^m), sized D (2^b)) ↔ m+m+1≤b := by
  have e := (remainder m).1
  have v := Nat.pow_le_pow_right (n:=2) (by decide) p
  rw [← bits (show 0<2^m+1 by omega) (between p),← e]
  constructor
  · rintro ⟨_,h⟩
    exact Capacity.smallest (by omega) h
  · intro l
    have hk : 2≤2^m+1 := by omega
    have q := Exposure.uniform hk (2^m) (Exposure.worst (2^m+1) (2^m))
    obtain ⟨D,_,g⟩ := Capacity.sufficiency hk (q.mpr (Nat.le_refl _))
    exact ⟨D,fun a z r => Nat.lt_of_lt_of_le (g a z r) l⟩

theorem fixed_layout (p : 1≤m) (b : Nat) :
    (∃ tag : Nat → Fin (2^m+1), serves tag (2^m) (2^b)) ↔ m+m+2≤b := by
  have e := (remainder m).2
  have v := Nat.pow_le_pow_right (n:=2) (by decide) p
  have h := Nat.pow_le_pow_right (n:=2) (by decide) (show m+m ≤ m+m+1 by omega)
  rw [Fixed.exact_size (by omega),e]
  exact bits (by omega) (Nat.le_trans (between p) h)

theorem seventeen :
    Compact.length 17 16 = 2^8+17 ∧ price 17 16 = 2^9+17 :=
  remainder 4

end Threshold
