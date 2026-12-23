import RareStarts
noncomputable section
namespace Window.PowerGap
open Finset

open scoped Classical
variable {B N T d X Y V E k : ℕ}

def charge (B T Y V : ℕ) := 9*Y+T*(T*V*(2*Y/B+1)+B)

def stable (N d X Y E k : ℕ) :=
  (E:ℚ)*|∑ j∈Ico X Y,bias N d j| ≤ k

theorem combined (p : Panel N d B T X Y V) (lo : X≤Y) (pos : 0<T)
    (fund : E*charge B T Y V≤T*k) : stable N d X Y E k := by
  have raw := sweep p.left p.modPos (Nat.lt_trans (by decide) p.long) p.curve T (Y-X)
  rw [Nat.add_sub_of_le lo] at raw
  have cost : (T:ℚ)*|∑ i∈Ico X Y,bias N d i| ≤ charge B T Y V := by
    have a : ((Y-X:ℕ):ℚ) ≤ Y := by exact_mod_cast Nat.sub_le Y X
    have b : (loss N d B T X Y:ℚ)≤((T*V*(2*Y/B+1):ℕ):ℚ) := by
      exact_mod_cast rare_count p
    apply raw.trans
    unfold charge
    push_cast at b ⊢
    gcongr
  unfold stable
  apply le_of_mul_le_mul_left _ (by exact_mod_cast pos : (0:ℚ)<T)
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left cost (by positivity : (0:ℚ)≤E)).trans
    (by exact_mod_cast fund)

def blocks (n k j : ℕ) := n/j-(n-k)/j

theorem blocks_eq (n k j : ℕ) : (n-k)/j+blocks n k j=n/j :=
  Nat.add_sub_of_le (Nat.div_le_div_right (Nat.sub_le ..))

def ideal (k X Y : ℕ) := ∑ j∈Ico X Y, (k:ℚ)/j

theorem ideal_dyadic (k r h : ℕ) (pos : 0<r) :
    ideal k r (r*2^h) ≤ (h:ℚ)*k := by
  unfold ideal
  induction h with
  | zero => simp
  | succ h ih =>
    have v : r≤r*2^h := Nat.le_mul_of_pos_right r (Nat.two_pow_pos _)
    have extra : r*2^h≤r*2^(h+1) := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (by omega))
    rw [←sum_Ico_consecutive _ v extra,Nat.cast_succ,add_mul,one_mul]
    apply add_le_add ih
    calc
      _ ≤ ∑ _ ∈ Ico (r*2^h) (r*2^(h+1)), (k:ℚ)/(↑(r*2^h:ℕ)) :=
        sum_le_sum fun _ hi => div_le_div_of_nonneg_left (by positivity)
          (by exact_mod_cast (pos.trans_le v)) (by exact_mod_cast (mem_Ico.mp hi).1)
      _ = _ := by
        rw [sum_const,Nat.card_Ico,nsmul_eq_mul,pow_succ,←mul_assoc,
          show r*2^h*2-r*2^h=r*2^h by omega]
        field_simp

end Window.PowerGap
