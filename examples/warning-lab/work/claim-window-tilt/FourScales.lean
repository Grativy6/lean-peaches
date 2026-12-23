import PayGap
import Reach16
namespace Window.Turn
open Window.K Window.Warning

-- A common position where all four enclosures already hold.
def bigStart : ℕ := 52691639992343
def exponent (k n : ℕ) := (ways n k).log2

theorem beyond {n : ℕ} (a : Extra n 16) (other : n≠33) :
    8192≤n.log2 ∧ bigStart≤n := by
  have d := (sixteen_next n a other).2.2.2.1
  have low : 2^46≤n := (Nat.pow_le_pow_right (by decide : 0<2) (by decide : 46≤8192)).trans d
  exact ⟨(Nat.le_log2 (by omega : n≠0)).mpr d,by unfold bigStart;omega⟩

theorem line16 {n m : ℕ} {q : ℤ} (lo : 1701≤n) (later : n<m) (step : 2≤q)
    (eq : poly 16 (shift 16 m)=q^16*poly 16 (shift 16 n)) :
    1≤shift 16 m-q*shift 16 n ∧ shift 16 n<q*18 := by
  have h := bound_positive (by decide : 0<16) (by unfold shift;omega : 0<shift 16 n)
    (by unfold shift;omega : shift 16 n<shift 16 m) step (by decide) (by decide) (by decide)
    (from16 lo) (from16 (by omega)) eq (one_dvd _) (one_dvd _)
  simpa only [line_value,pow_one,mul_one] using h

theorem line23 {n m : ℕ} {q : ℤ} (lo : 80728≤n) (later : n<m) (step : 2≤q)
    (eq : poly 23 (shift 23 m)=q^23*poly 23 (shift 23 n)) :
    2≤shift 23 m-q*shift 23 n ∧ shift 23 n^2*2<q*3697 := by
  have half (s : ℕ) : 2 ∣ value (shift 23 s) line := by
    rw [line_value,shift];omega
  have h := bound_positive (by decide : 0<23) (by unfold shift;omega : 0<shift 23 n)
    (by unfold shift;omega : shift 23 n<shift 23 m) step (by decide) (by decide) (by decide)
    (from23 lo) (from23 (by omega)) eq (half _) (half _)
  simpa only [line_value] using h

theorem eight {n m : ℕ} {q : ℤ} (lo : 47312≤n) (later : n<m) (step : 2≤q)
    (eq : poly 16 (shift 16 m)=q^8*poly 16 (shift 16 n)) :
    4≤value (shift 16 m) second-q*value (shift 16 n) second ∧ shift 16 n*4<q*3361 := by
  have h := bound_positive (by decide : 0<8) (by unfold shift;omega : 0<shift 16 n)
    (by unfold shift;omega : shift 16 n<shift 16 m) step (by decide) (by decide) (by decide)
    (from8 lo) (from8 (by omega)) eq (on_shift grid2 (by omega)) (on_shift grid2 (by omega))
  simpa only [pow_one,Nat.cast_ofNat] using h

theorem four {n m : ℕ} {q : ℤ} (lo : 53189133≤n) (later : n<m) (step : 2≤q)
    (eq : poly 16 (shift 16 m)=q^4*poly 16 (shift 16 n)) :
    64≤value (shift 16 m) fourth-q*value (shift 16 n) fourth ∧
    shift 16 n*64<q*5053441 := by
  have h := bound_positive (by decide : 0<4) (by unfold shift;omega : 0<shift 16 n)
    (by unfold shift;omega : shift 16 n<shift 16 m) step (by decide) (by decide) (by decide)
    (from4 lo) (from4 (by omega)) eq (on_shift grid4 (by omega)) (on_shift grid4 (by omega))
  simpa only [pow_one,Nat.cast_ofNat] using h

theorem parity {n m : ℕ} {q : ℤ} (lo : bigStart≤n) (later : n<m) (step : 2≤q)
    (eq : poly 16 (shift 16 m)=q^2*poly 16 (shift 16 n)) :
    114688≤q*value (shift 16 n) eighth-value (shift 16 m) eighth ∧
    shift 16 n*114688<q*1483659018241 := by
  unfold bigStart at lo
  have h := bound_negative (by decide : 0<2) (by unfold shift;omega : 0<shift 16 n)
    (by unfold shift;omega : shift 16 n<shift 16 m) step (by decide) (by decide) (by decide)
    (from2 lo) (from2 (by omega)) eq (on_shift grid8 (by omega)) (on_shift grid8 (by omega))
  simpa only [pow_one,Nat.cast_ofNat,neg_neg] using h

end Window.Turn
