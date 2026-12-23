import OneStep
import FixedCases

namespace Window.Amp

def gain (k n : ℕ) : ℕ → ℕ
  | 0 => 1
  | a+1 => gain k n a * jump k n a

theorem accumulated {k n : ℕ} (lo : k<n) (a : ℕ) :
    spacing k n a=spacing k n 0*gain k n a := by
  induction a with
  | zero => simp [gain]
  | succ a ih => rw [price_step lo,ih,gain,mul_assoc]

theorem gain_positive {k n : ℕ} (lo : k<n) (a : ℕ) : 0<gain k n a := by
  have h := spacing_pos lo a
  rw [accumulated lo] at h
  exact Nat.pos_of_mul_pos_left h

theorem equivalent {k n : ℕ} (hk : 0<k) (far : 3*k<n) (a m : ℕ) :
    Enough k n a m ↔ Enough k n 0 (m*gain k n a) := by
  rw [capacity hk (by omega),capacity hk (by omega),accumulated (by omega : k<n) a,
      mul_comm (spacing _ _ 0),←mul_assoc]

-- No binomial coefficients appear in this expression.
def unitSize (k n a : ℕ) := gain k n a * sizeUnit k n
def quotePrice (k n a : ℕ) := (k * L k - 1) / unitSize k n a + 1

theorem unit_pos {k n : ℕ} (far : 3*k<n) (a : ℕ) : 0<unitSize k n a :=
  Nat.mul_pos (gain_positive (by omega) a)
    (Nat.mul_pos (Nat.mul_pos (ratio_pos (by omega)) (by omega)) (by unfold gap;omega))

theorem price_law {k n : ℕ} (hk : 0<k) (far : 3*k<n) (a m : ℕ) :
    Enough k n a m ↔ quotePrice k n a≤m := by
  have pos := Nat.mul_pos hk (show 0<L k from Nat.lcmUpto_pos _)
  rw [equivalent hk far,exact_price hk far,quotePrice,Nat.succ_le_iff,
      Nat.div_lt_iff_lt_mul (unit_pos far a),unitSize,←mul_assoc]
  omega

theorem exact_quote {k n : ℕ} (hk : 0<k) (far : 3*k<n) (a : ℕ) :
    quotePrice k n a=states k n a := by
  have both (b : ℕ) := (price_law hk far a b).symm.trans (least_states hk (by omega) a b)
  exact le_antisymm ((both _).mpr le_rfl) ((both _).mp le_rfl)

theorem surplus {k n : ℕ} (hk : 0<k) (far : 3*k<n) (a : ℕ) :
    Fixed k n a ↔ k*L k ≤ unitSize k n a := by
  rw [fixed_iff hk (by omega),equivalent hk far,one_mul,exact_price hk far,unitSize]

def needed (k n : ℕ) :=
  ((List.range (2*k+1)).find? (fun a => decide (k*L k ≤ unitSize k n a))).getD (2*k)

theorem needed_eq {k n : ℕ} (hk : 0<k) (far : 3*k<n) : needed k n=cutoff k n := by
  unfold needed cutoff find
  have eq : (fun a => decide (k*L k ≤ unitSize k n a))=(fun a => decide (Fixed k n a)) := by
    funext a
    simp [surplus hk far]
  rw [eq]

def answer (k n : ℕ) : Bool :=
  if k=0 then decide (0<n)
  else if n≤3*(k+1) then decide (n=2*k+1)
  else decide (Clears k n (needed k n))

theorem correct (k n : ℕ) :
    answer k n=true ↔ Window.Warning.Extra n k := by
  unfold answer
  split
  · subst k;rw [Window.Warning.zero_iff,decide_eq_true_eq]
  split
  · rename_i small
    rw [Window.Center.band_iff k n (by omega) small,decide_eq_true_eq]
  · have hk : 0<k := by omega
    have far : 3*k<n := by omega
    rw [decide_eq_true_eq,needed_eq hk far,useful hk far]

theorem ordinary (k n : ℕ) : answer k n=true ↔
    k<n ∧ ∃ b : ℕ, (∑ j ∈ Finset.range (k+1), n.choose j)=2^b := by
  rw [correct,Window.Warning.power_iff,Window.Center.standard_count]

end Window.Amp
