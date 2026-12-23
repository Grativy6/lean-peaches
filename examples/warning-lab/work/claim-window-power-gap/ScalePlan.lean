import Powers
import LatePrice
noncomputable section
namespace Window.PowerGap
open Window.FactorGap Window.Beyond Finset Window.K Window.Warning Window.Center

set_option exponentiation.threshold 9000

variable {s C k n P L h A b : ℕ}

def breadth (s : ℕ) := 2^(s+8)
def bands (s : ℕ) := 6*s+46

theorem ample (s : ℕ) : 256≤breadth s :=
  Nat.pow_le_pow_right (by decide : 0<2) (show 8≤s+8 by omega)

theorem ratio (s : ℕ) : breadth s=256*2^s := by
  rw [breadth,pow_add,mul_comm];rfl

theorem window_size (s : ℕ) : 2^bands s≤breadth s^6 := by
  rw [breadth,←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by unfold bands;omega)

theorem weight_size (s : ℕ) : PriceTag (breadth s^45) (breadth s^94) (3*(bands s+2)) := by
  rw [show 3*(bands s+2)=18*(s+8) by unfold bands;omega]
  exact booking _

def firstLimit (L k : ℕ) := (L/256)*k
def lastLimit (L k h : ℕ) := firstLimit L k*2^h

theorem bit_ceiling (s : ℕ) : (s+8)*4098≤breadth s^3 := by
  induction s with
  | zero => decide
  | succ s ih =>
    have e : breadth (s+1)=breadth s*2 := by
      unfold breadth;rw [show s+1+8=s+8+1 by omega,pow_succ]
    rw [e,mul_pow]
    exact le_trans (by nlinarith : (s+1+8)*4098 ≤ (s+8)*4098*2^3)
      (Nat.mul_le_mul_right _ ih)

structure Run (s k n : ℕ) : Prop where
  lower : breadth s^1024 ≤ k
  upper : k < (2*breadth s)^1024
  box : n < (2^s*k)^2
  prior : k^2<256*n
  past : 3*k<n

theorem Run.large (r : Run s k n) : 2^511≤k := by
  have h := r.lower
  rw [breadth,←pow_mul] at h
  exact (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 511≤(s+8)*1024)).trans h

theorem Run.scale (r : Run s k n) : n≤breadth s^2*k^2 := by
  have le : 2^s≤breadth s :=
    Nat.pow_le_pow_right (by decide) (by omega : s≤s+8)
  rw [←mul_pow]
  exact r.box.le.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ le) _)

theorem Run.bit_length (r : Run s k n) : 512≤n.log2+1 ∧ n.log2+1≤breadth s^3 := by
  have long := r.large
  have past := r.past
  have cap : 2*breadth s≤breadth s^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (le_trans (by decide) (ample _))
  have e := r.upper.trans_le (Nat.pow_le_pow_left cap _)
  have vol : n < 2^((s+8)*4098) := by
    calc
      _ ≤ _ := r.scale
      _ < breadth s^2*((breadth s^2)^1024)^2 :=
        Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left e (by decide))
          (pow_pos (by have := ample s;omega) _)
      _ = breadth s^4098 := by ring
      _ = _ := by rw [breadth,pow_mul 2 (s+8)]
  have low := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (lt_trans (by omega : 2^511<n) Nat.lt_log2_self)
  have high := (Nat.log2_lt (by omega : n≠0)).mpr vol
  exact ⟨low,(show n.log2+1≤(s+8)*4098 by omega).trans (bit_ceiling s)⟩

theorem Run.cut (r : Run s k n) :
    k≤firstLimit (n.log2+1) k ∧
    256*firstLimit (n.log2+1) k≤(n.log2+1)*k ∧
    (n.log2+1)*k≤512*firstLimit (n.log2+1) k := by
  have := r.bit_length.1
  unfold firstLimit;rw [←mul_assoc,←mul_assoc]
  exact ⟨Nat.le_mul_of_pos_left _ (by omega),
    Nat.mul_le_mul_right _ (by omega),Nat.mul_le_mul_right _ (by omega)⟩

end Window.PowerGap
