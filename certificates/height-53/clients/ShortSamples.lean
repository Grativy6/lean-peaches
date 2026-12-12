import clients.QuotientReturn
import clients.SquareCuts

/-! Fit 2a³ labels and sample the longer walk on a square of side
2a². Each sample beyond the fit needs fewer than 2a signed errors.
The observations used for calibration are shared by all samples. -/
namespace CleanPeaches.QuotientReturn
open Finset MeanTest SquareReading

def side (a : ℕ) := 2*a^2
def fit (a : ℕ) := 2*a^3
def address (a i : ℕ) := (i+1)*side a

def sample (a i : ℕ) : ℤ :=
  if i < a then 0 else ⌊read (a^3) (address a i)⌋

def bill (v : ℤ) (a : ℕ) : ℕ := ∑ i ∈ range (side a), (v*sample a i).toNat
def cost (a : ℕ) := min (bill 1 a) (bill (-1) a)

theorem sizes (a : ℕ) : a*side a = fit a ∧ (side a)^2 = (2*a)*fit a := by
  unfold side fit
  constructor <;> ring

theorem broad (a : ℕ) : a ≤ side a :=
  (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (by decide))

theorem short {a i : ℕ} (ap : 0 < a) (inside : i < side a) :
    width (fit a) (address a i) < 2*a := by
  rw [width,Nat.div_lt_iff_lt_mul (Nat.succ_pos _)]
  have lo : address a i ≤ (side a)^2 := by rw [sq];exact Nat.mul_le_mul_right _ inside
  apply lo.trans_lt
  rw [(sizes a).2]
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by positivity)

theorem readings {a : ℕ} (ap : 0 < a) :
    (∑ i ∈ range (side a), width (fit a) (address a i)) ≤ 2*fit a := by
  apply (sum_le_card_nsmul _ _ (2*a) (fun _ h ↦ (short ap (mem_range.mp h)).le)).trans_eq
  rw [card_range,smul_eq_mul]
  unfold fit side
  ring

theorem value {a i : ℕ} (ap : 0 < a) (late : a ≤ i) :
    sample a i = walk (address a i) := by
  have after : fit a < address a i := by
    rw [← (sizes a).1,address]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (ap.trans_le (broad a))
  rw [sample,ite_eq_right (by omega : ¬ i<a),exact_read (by positivity : 0 < a^3) after,
    Int.floor_intCast]

theorem error {a : ℕ} (ap : 0 < a) (i : ℕ) :
    |walk (address a i)-sample a i| ≤ ((if i < a then fit a else 0 : ℕ):ℤ) := by
  split
  · rename_i small
    have low : address a i ≤ fit a := by
      rw [← (sizes a).1]
      exact Nat.mul_le_mul_right _ small
    rw [sample,ite_eq_left small,sub_zero]
    exact (SquareGrid.walk_le _).trans (by exact_mod_cast low)
  · rename_i late
    rw [value ap (le_of_not_gt late),sub_self,abs_zero,Nat.cast_zero]

theorem charge {v : ℤ} (unit : |v| = 1) {a i : ℕ} (ap : 0 < a) (inside : i < side a) :
    SquareGrid.charge v (side a) (address a i) ≤
      2*side a + (if i<a then fit a else 0) + (v*sample a i).toNat := by
  have le : address a i ≤ (side a)^2 := by rw [sq];exact Nat.mul_le_mul_right _ inside
  have low : side a ≤ address a i := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have ret := signed (le.trans_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide)))
  rw [min_eq_left low] at ret
  have x : v*(walk (address a i)-sample a i) ≤ ((if i<a then fit a else 0 : ℕ):ℤ) :=
    (le_abs_self _).trans (by rw [abs_mul,unit,one_mul];exact error ap _)
  have y : -(v*walk (side a)) ≤ side a :=
    (neg_le_abs _).trans (by rw [abs_mul,unit,one_mul];exact SquareGrid.walk_le _)
  have z : v*sample a i ≤ (↑(v*sample a i).toNat:ℤ) := Int.toNat_le.mp le_rfl
  rw [SquareGrid.charge,Int.toNat_le,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [x,y,z,congrArg (fun w : ℤ ↦ v*w) ret]

theorem row_paid {a : ℕ} (ap : 0 < a) {v : ℤ} (unit : |v| = 1) :
    SquareGrid.bill v (side a) (SquareGrid.endpoint (side a)) ≤
      3*(side a)^2 + bill v a := by
  have h := sum_le_sum (s:=range (side a)) (fun i hi ↦ charge unit ap (mem_range.mp hi))
  have cut : ((range (side a)).filter fun i ↦ i<a) = range a := by
    ext i
    simp only [mem_filter,mem_range]
    exact ⟨And.right,fun p ↦ ⟨p.trans_le (broad a),p⟩⟩
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,←sum_filter,cut,
    sum_const,card_range,smul_eq_mul,smul_eq_mul] at h
  refine h.trans (Nat.add_le_add_right ?_ _)
  unfold side fit
  nlinarith [show 0 ≤ (a:ℤ)^4 by positivity]

theorem upper {a : ℕ} (ap : 0 < a) :
    SquareGrid.cost (side a) ≤ 3*(side a)^2 + cost a := by
  unfold cost SquareGrid.cost
  rcases le_total (bill 1 a) (bill (-1) a) with h|h
  · rw [min_eq_left h]
    exact (min_le_left ..).trans (row_paid ap (by decide))
  · rw [min_eq_right h]
    exact (min_le_right ..).trans (row_paid ap (by decide))

/-- The single remaining condition concerns only integer scores
computed by the calibrated row. -/
theorem rh_of_samples {C : ℕ}
    (h : ∀ K : ℕ, ∃ a ≥ K, cost a ≤ C * (side a)^2) :
    _root_.RiemannHypothesis := by
  apply SquareGrid.rh_of_cost (C:=3+C)
  intro K
  obtain ⟨a,late,ok⟩ := h (max K 1)
  have p : 0 < a := (le_max_right ..).trans late
  exact ⟨side a,((le_max_left ..).trans late).trans (broad a),
    (upper p).trans ((Nat.add_le_add_left ok _).trans_eq (by ring))⟩

end CleanPeaches.QuotientReturn
