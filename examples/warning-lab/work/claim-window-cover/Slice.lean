import AnyJump
import CoverBound

/- Work in a field for interpolation. Denominators in the binomial
   polynomials need not be units in the ring of 2-adic integers. -/
noncomputable section
namespace Window.Cover
open Finset Polynomial Window.K Window.Warning

def term : ℕ → ℚ_[2][X]
  | 0 => 1
  | j+1 => C ((j+1 : ℚ_[2])⁻¹) * (X - C (j:ℚ_[2])) * term j

def total : ℕ → ℚ_[2][X]
  | 0 => 1
  | k+1 => total k + term (k+1)

theorem term_count (n j : ℕ) : (term j).eval (n : ℚ_[2]) = choose n j := by
  induction j with
  | zero => simp [term,K.choose]
  | succ j ih =>
    have row := congrArg (fun m : ℕ => (m:ℚ_[2])) (adjacent n j)
    push_cast at row
    have nz : (j:ℚ_[2])+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    rw [term,eval_mul,eval_mul,eval_C,eval_sub,eval_X,eval_C,ih,mul_assoc,
      inv_mul_eq_div,div_eq_iff nz]
    linear_combination -row

theorem total_count (n k : ℕ) : (total k).eval (n : ℚ_[2]) = ways n k := by
  induction k with
  | zero => simp [total,zero_limit]
  | succ k ih =>
    rw [total,eval_add,term_count,ih,increment,Nat.cast_add]

theorem term_degree (j : ℕ) : (term j).natDegree ≤ j := by
  induction j with
  | zero => simp [term]
  | succ j ih =>
    rw [term]
    have h := natDegree_mul_le (p:=C (((j:ℚ_[2])+1)⁻¹)) (q:=X-C (j:ℚ_[2]))
    rw [natDegree_C,natDegree_X_sub_C,zero_add] at h
    exact natDegree_mul_le.trans ((Nat.add_le_add h ih).trans (by omega))

theorem total_degree (k : ℕ) : (total k).natDegree ≤ k := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [total]
    exact (natDegree_add_le _ _).trans (max_le (by omega) (term_degree _))

-- A slice fixes the low b digits of the count to those of y.
def Slice (k b y n : ℕ) : Prop := y ≡ ways n k [MOD 2^b]

def atlas (k b y : ℕ) := book (Slice k b y) (k.log2+b)

theorem stable_slice (k b y : ℕ) (hk : 0 < k) :
    Stable (Slice k b y) (k.log2+b) := by
  intro n hn z hz
  cases b with
  | zero => simp [Slice,Nat.ModEq,Nat.mod_one]
  | succ b =>
    obtain ⟨lo,hi⟩ := Binary.top k hk
    have h := congrFun ((Lift.trace_iff _ _ _ n z lo hi).mpr hz) 0
    exact Nat.ModEq.trans hn h

theorem atlas_exact (k b y : ℕ) (hk : 0 < k) :
    Exact (Slice k b y) (atlas k b y) :=
  exact_book (stable_slice k b y hk)

theorem atlas_least (k b y : ℕ) {s : Finset End} (he : Exact (Slice k b y) s) :
    (atlas k b y).card ≤ s.card := least_book he

theorem has_miss (k b y : ℕ) (hk : 0 < k) : ∃ n, ¬Slice k (b+1) y n := by
  by_contra! every
  have h := Nat.ModEq.trans (Nat.ModEq.symm (every 0)) (every 1)
  have t := h.of_dvd (Nat.pow_dvd_pow 2 (show 1 ≤ b+1 by omega))
  rw [saturated 0 k (by omega),saturated 1 k hk] at t
  exact (by decide : ¬(2^0 ≡ 2^1 [MOD 2^1])) t

theorem atlas_bound (k b y : ℕ) (hk : 0 < k) : (atlas k b y).card ≤ k := by
  cases b with
  | zero =>
    have hs : Exact (Slice k 0 y) {(0,0)} := by
      intro n
      simp [Slice,Fits,Nat.ModEq,Nat.mod_one]
    exact (atlas_least _ _ _ hs).trans (by rw [card_singleton];omega)
  | succ b =>
    let F := total k - C (y:ℚ_[2])
    have deg : F.natDegree ≤ k :=
      (natDegree_sub_le _ _).trans (max_le (total_degree k) (by simp))
    have repr (n : ℕ) : Slice k (b+1) y n ↔
        ‖F.eval (n:ℚ_[2])‖ ≤ (2:ℝ)^(-((b+1:ℕ):ℤ)) := by
      rw [Slice,same_digits]
      simp only [F,eval_sub,eval_C,total_count]
    exact (book_bound _ (has_miss _ _ _ hk) F (by positivity) repr).trans deg

theorem zero_ending (k b n : ℕ) (hk : 0 < k) :
    2^b ∣ ways n k ↔ ∃ a ∈ atlas k b 0, Fits a n := by
  rw [←atlas_exact k b 0 hk,Slice,Nat.ModEq,Nat.zero_mod,eq_comm,Nat.dvd_iff_mod_eq_zero]

end Window.Cover
