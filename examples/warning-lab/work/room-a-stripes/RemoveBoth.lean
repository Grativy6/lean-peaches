import FromNinetyOne
import ExactDistance

noncomputable section
namespace Stripes.Expansion
open Finset Center Slide Stride
open Window.Settling (cleared falling)

variable {a b i J k m g p v H R t j : ℕ}

theorem outside (small : b ≤ 1) (start : b ≤ J) (limit : J+1 < 2^g)
    (pos : 1 ≤ p) (deep : p+3=g) (high : 4*g ≤ m)
    (digits : m < 2^(p+1)) (top : row b m t-b ≤ 2^(2*m-p))
    (early : m ≤ H) (read : Reading b m R J H a t) :
    Clear a J (3*g) := by
  let k := row b m t
  have init : b ≤ k := Nat.le_add_right _ _
  have dv : 2^m ∣ k-b := by simp [k,row]
  intro i le close
  have same := dvd_trans (pow_dvd_pow (2:ℤ) (Nat.le_succ (3*g))) close
  have low : J < 2^g := by omega
  have new := old_sample le read.above low start init
    (dvd_trans (pow_dvd_pow _ (by omega : 3*g ≤ m)) dv) (by omega) same read.hit
  have live := new.trans ((le.trans_lt read.above).trans_le read.inside)
  obtain ⟨v,lt,price,ti,refined⟩ := precise read.above le low new live dv (by omega)
    (short_row small limit i le) same read.hit early
  have paid : (2:ℤ)^(m+i-v) ∣ (a:ℤ)-i := by
    rw [← Moments.high_int,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
    exact refined.of_le (by omega)
  have near := dvd_trans (pow_dvd_pow _ (by omega : m ≤ m+i-v)) paid
  have below := force_size small new (le.trans_lt read.above) read.inside price
    (by omega : v ≤ p+2) paid (by omega) top digits
  exact no_room new (le.trans_lt read.above) read.inside (row_size new.le) (by omega) top
    (corrected read.above le low small new live dv (by omega) pos (by omega)
      below price near refined read.hit early)

/-- At a near miss to -1, the denominator cost is exactly the order
    of j+1. The j-th weight difference already pays that cost. -/
theorem next_to_one (limit : J+1 < 2^g) (near : 2^g ∣ a+1) (m t : ℕ) :
    High (shift 1 m t a J) m := by
  apply High.sum
  intro j mem
  have le := mem_range_succ_iff.mp mem
  obtain ⟨u,price,ord⟩ := positive_price j
  have lt := price.trans_lt (Nat.log_lt_of_lt_pow (by omega) (by omega : j+1 < 2^g))
  have cost := same_price a ord (dvd_trans (pow_dvd_pow _ lt) near)
  have change := weight_diff (show 1 ≤ row 1 m t from Nat.le_add_right _ _)
    (by simp [row] : 2^m ∣ row 1 m t-1) j
  have := adjacent j
  exact (change.div cost).of_le (by omega)

theorem away (small : b ≤ 1) (le : b ≤ J) (limit : J+1 < 2^g)
    (deep : 4*g ≤ m) (earlier : 1 ≤ g) (precise : m ≤ H) (room : R ≤ H)
    (tail : H+R ≤ J+1) (safe : Clear a J (3*g)) (read : Reading b m R J H a t) :
    False := by
  have old := old_root le read safe (by omega : m-3*g ≤ H) (by omega)
  have pos := Mass.positive old (by omega)
  rw [show b=1 by omega] at read old
  have near : 2^g ∣ a+1 := by
    have pay : (2:ℤ)^(m-3*g) ∣ (1:ℤ)+a := by simpa [Slide.old,cleared,falling] using old
    rw [add_comm] at pay
    exact dvd_trans (Nat.pow_dvd_pow _ (by omega : g ≤ m-3*g)) (by exact_mod_cast pay)
  have cost := next_to_one limit near m t
  have fixed := mul_int cost ((factor 1).eval (a:ℤ))
  have val := ((base_law (by omega : 1 ≤ J) read).of_le (by omega : (m:ℤ) ≤ H)).sub fixed
  rw [add_sub_cancel_right,Moments.high_int] at val
  have high : 2^m ∣ a+1 := by
    have pay : (2:ℤ)^m ∣ (1:ℤ)+a := by simpa [cleared,falling] using val
    rw [add_comm] at pay
    exact_mod_cast pay
  have add : 2^m ∣ row 1 m t-1 := by simp [row]
  have even : 2 ∣ 2^m*t := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have odd : Odd (row 1 m t) := by rw [Nat.odd_iff,row];omega
  exact negative_exclusion (by omega : 1 ≤ J) read.above read.inside odd read.top tail
    limit (by omega : g ≤ m) (by rw [old_order];omega) (by rw [old_order];omega)
    add high read.hit

end Stripes.Expansion
