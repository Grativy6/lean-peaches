import TwoCounts
import ExactSieve
namespace Window.Derivative
open Finset Window.K Window.Settling Window.Missing Window.Roots

-- An entirely finite instrument. Only the ordinary count appears.
def sample (k d L : ℕ) := census k k.log2 (max ((d-1)/2) (L-k.log2)) d L

def measuredCount (k q d j : ℕ) :=
  if q+1+j<fee k+d then
    2*sample k d (fee k+d-(j+1))-sample k d (fee k+d-j)
  else sample k d (q+1)

def measuredExact (k q d j : ℕ) :=
  measuredCount k q d j - (if j=0 then 0 else measuredCount k q d (j-1))

theorem sample_eq (k d L N : ℕ) : sample k d L=(support k L d N).card := by
  unfold sample
  exact (evaluate (cap k) (by omega) (by omega) N).symm

theorem measure_eq {k q d : ℕ} (cert : Safe k q) (deep : Deep k q d) (j : ℕ) :
    measuredCount k q d j=priceAtMost k j := by
  rw [all_prices cert deep]
  simp only [measure,measuredCount,labelsAt,fun x => sample_eq k d x 0]

theorem computed {k q d : ℕ} (cert : Safe k q) (deep : Deep k q d) (j : ℕ) :
    measuredExact k q d j=priceIs k j := by
  rw [measuredExact,measure_eq cert deep,measure_eq cert deep]
  cases j with
  | zero => simp [priceAtMost,priceIs]
  | succ n => rw [difference];simp

open Polynomial

-- Evaluate both polynomials and their derivatives in one ordinary recurrence.
def jet (n : ℤ) : ℕ → (ℤ × ℤ) × (ℤ × ℤ)
  | 0 => ((1,0),(1,0))
  | k+1 =>
    let t := jet n k
    let f := (n-(k:ℤ))*t.1.1
    let g := t.1.1+(n-(k:ℤ))*t.1.2
    ((f,g),(((k:ℤ)+1)*t.2.1+f,((k:ℤ)+1)*t.2.2+g))

theorem jet_eq (n : ℤ) (k : ℕ) :
    jet n k=(((falling k).eval n,(falling k).derivative.eval n),
      ((cleared k).eval n,(cleared k).derivative.eval n)) := by
  induction k with
  | zero => simp [jet,cleared,falling]
  | succ k ih =>
    simp [jet,ih,cleared,falling,derivative_mul,derivative_sub,derivative_add]

-- Use the full period of both polynomial evaluations if a smaller
-- branch certificate is unavailable.
def safeTest (k q : ℕ) :=
  (List.range (2^(q+(q+1)))).all fun n =>
    decide ((2:ℤ)^(q+(q+1)) ∣ (jet (n:ℤ) k).2.1 →
      ¬(2:ℤ)^(q+1) ∣ (jet (n:ℤ) k).2.2)

theorem repeat_eval (P : Polynomial ℤ) {a b n : ℕ} (lo : a≤b) :
    ((2:ℤ)^a ∣ P.eval ((n%2^b:ℕ):ℤ)) ↔ ((2:ℤ)^a ∣ P.eval (n:ℤ)) := by
  let f := Int.castRingHom (ZMod (2^a))
  have cv (t : ℤ) : (2:ℤ)^a ∣ t ↔ f t=0 := by
    simpa [f] using (ZMod.intCast_zmod_eq_zero_iff_dvd t (2^a)).symm
  have sm : f ((n%2^b:ℕ):ℤ)=f (n:ℤ) := by
    rw [map_natCast,map_natCast,ZMod.natCast_eq_natCast_iff]
    exact Nat.mod_mod_of_dvd n (Nat.pow_dvd_pow 2 lo)
  rw [cv,cv,←eval₂_at_apply,←eval₂_at_apply,sm]

theorem safe_iff (k q : ℕ) : safeTest k q=true ↔ Safe k q := by
  simp only [safeTest,jet_eq,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · intro h n
    simpa only [repeat_eval _ (Nat.le_refl (q+(q+1))),
      repeat_eval _ (Nat.le_add_left (q+1) q)]
      using h _ (Nat.mod_lt n (Nat.two_pow_pos (q+(q+1))))
  · exact fun h n _ => h n

end Window.Derivative
