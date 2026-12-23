import Continue
import Prices

/- Count a reading inside an arbitrary branch of input positions.
   We keep exactly one period. Each split consumes one remaining digit. -/
namespace Window.Census
open Finset Window.K Window.Samples Window.Cover
open scoped Classical

theorem rectangle (f : ℕ → ℕ) (p q : ℕ) (pos : 0 < p) :
    ∑ x ∈ range (p*q), f x = ∑ r ∈ range p, ∑ t ∈ range q, f (r+p*t) := by
  rw [← Finset.sum_product' (f:=fun i j => f (i+p*j))]
  symm
  apply Finset.sum_bij (fun a _ => a.1+p*a.2)
  · rintro ⟨i,j⟩ h
    obtain ⟨hi,hj⟩ := mem_product.mp h
    apply mem_range.mpr
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_left p (show j+1≤q from mem_range.mp hj))
    rw [Nat.mul_succ]
    exact (Nat.add_lt_add_right (mem_range.mp hi) _).trans_eq (Nat.add_comm _ _)
  · rintro ⟨i,j⟩ u ⟨k,l⟩ v eq
    have e := congrArg (·%p) eq
    dsimp only at e eq
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (mem_range.mp (mem_product.mp u).1),
        Nat.mod_eq_of_lt (mem_range.mp (mem_product.mp v).1)] at e
    change i=k at e
    subst k
    rw [Nat.mul_left_cancel pos (Nat.add_left_cancel eq)]
  · intro x h
    have lt := mem_range.mp h
    rw [Nat.mul_comm] at lt
    exact ⟨(x%p,x/p), mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ pos),
      mem_range.mpr ((Nat.div_lt_iff_lt_mul pos).mpr lt)⟩, Nat.mod_add_div _ _⟩
  · exact fun _ _ => rfl

def yes (k b y n : ℕ) := if ways n k % 2^b = y%2^b then 1 else 0

def count (k m a r b y : ℕ) :=
  ∑ t ∈ range (2^(b-a)), yes k b y (r + stride m a*t)

theorem census (k b y : ℕ) :
    (rows k b y).card = ∑ i ∈ range (2^k.log2), count k k.log2 0 i b y := by
  rw [rows,card_filter,pow_add,rectangle _ _ _ (Nat.two_pow_pos _)]
  rfl

theorem divide (k m a r b y : ℕ) (lt : a < b) :
    count k m a r b y = count k m (a+1) r b y + count k m (a+1) (r+stride m a) b y := by
  unfold count
  rw [show b-a=b-(a+1)+1 by omega,pow_succ',rectangle _ _ _ (by decide : 0<2)]
  rw [sum_range_succ,sum_range_succ,sum_range_zero,zero_add]
  have q : stride m (a+1) = stride m a*2 := Nat.pow_succ _ _
  rw [q]
  congr 1
  · apply sum_congr rfl
    intro t _
    rw [zero_add,mul_assoc]
  · apply sum_congr rfl
    intro t _
    rw [mul_add,mul_one,←add_assoc,←mul_assoc]

theorem class_size (x b c : ℕ) (small : x < 2^b) :
    (∑ t ∈ range (2^(b+c)), if t%2^b=x then 1 else 0) = 2^c := by
  rw [pow_add,rectangle _ _ _ (Nat.two_pow_pos _)]
  rw [sum_eq_single_of_mem x (mem_range.mpr small)]
  · simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]
  · intro r hr ne
    simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (mem_range.mp hr),ne]

theorem live_count {k m a r v : ℕ} (h : Stable k m a r v) (hi : k < 2*2^m)
    (b y : ℕ) (le : v ≤ b) (floor : a ≤ v) :
    count k m a r b y = if ways r k % 2^v = y%2^v then 2^(v-a) else 0 := by
  let d := b-v
  have e (t : ℕ) : yes k b y (r+stride m a*t) =
      if ways r k % 2^v = y%2^v ∧ t%2^d = reverseDigits k m a r v y d then 1 else 0 := by
    have h' := h.read_iff hi y d t
    rw [show v+d=b by unfold d;omega,reading,Nat.ModEq,Nat.ModEq] at h'
    simp only [yes,h']
  unfold count
  simp_rw [e]
  by_cases good : ways r k % 2^v = y%2^v
  · simp only [good,true_and,ite_true]
    rw [show b-a=d+(v-a) by unfold d;omega]
    exact class_size _ _ _ (reverse_lt _ _ _ _ _ _ _)
  · simp [good]

end Window.Census
