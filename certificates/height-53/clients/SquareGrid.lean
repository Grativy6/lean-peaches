import clients.SquareReading

/-! One observation anywhere in each interval of length H suffices.
Only one sign of the entire family of observations has to be paid. -/
namespace CleanPeaches.SquareGrid
open Finset MeanTest OneSide SquareReading ArithmeticFunction

def Inside (H : ℕ) (atBlock : ℕ → ℕ) : Prop :=
  ∀ i < H, i*H ≤ atBlock i ∧ atBlock i ≤ (i+1)*H

def charge (v : ℤ) (H n : ℕ) := (-v * square H n).toNat

def bill (v : ℤ) (H : ℕ) (atBlock : ℕ → ℕ) :=
  ∑ i ∈ range H, charge v H (atBlock i)

def endpoint (H i : ℕ) := (i+1)*H

theorem endpoints (H : ℕ) : Inside H (endpoint H) := by
  intro i _
  exact ⟨Nat.mul_le_mul_right H (Nat.le_succ i),le_rfl⟩

theorem move {i j : ℕ} (le : i ≤ j) : |walk j - walk i| ≤ (j:ℤ) - i := by
  have eq : walk j - walk i = ∑ d ∈ Ioc i j, moebius d := by
    rw [walk,walk,← sum_Ioc_consecutive _ (Nat.zero_le i) le,add_sub_cancel_left]
  rw [eq]
  apply (abs_sum_le_sum_abs ..).trans
  have upper := sum_le_card_nsmul (Ioc i j) (fun d ↦ |moebius d|) 1
    (fun _ _ ↦ abs_moebius_le_one)
  simpa [Nat.card_Ioc,Nat.cast_sub le] using upper

theorem walk_le (i : ℕ) : |walk i| ≤ i := by
  simpa [walk] using move (Nat.zero_le i)

theorem in_block {v : ℤ} (unit : |v| = 1) {H i n t : ℕ} (inside : i < H)
    (n₀ : i*H ≤ n) (n₁ : n ≤ (i+1)*H) (t₀ : i*H ≤ t) (t₁ : t ≤ (i+1)*H) :
    (v * walk n).toNat ≤ 3*H + charge v H t := by
  have span : |walk n - walk t| ≤ (H:ℤ) := by
    rw [Nat.succ_mul] at n₁ t₁
    rcases le_total t n with h|h
    · exact (move h).trans (by omega)
    rw [abs_sub_comm]
    exact (move h).trans (by omega)
  have low : |walk (min H t)| ≤ (H:ℤ) := (walk_le _).trans (by exact_mod_cast min_le_left H t)
  have short : t < (H+1)^2 := lt_of_le_of_lt (t₁.trans (Nat.mul_le_mul_right H inside))
    (by nlinarith)
  have a : v*(walk n-walk t) ≤ H := (le_abs_self _).trans (by rw [abs_mul,unit,one_mul];exact span)
  have b : v*walk (min H t) ≤ H := (le_abs_self _).trans (by rw [abs_mul,unit,one_mul];exact low)
  have c : -v*square H t ≤ (charge v H t:ℤ) := Int.toNat_le.mp le_rfl
  have row := signed short
  rw [Int.toNat_le]
  push_cast
  linarith only [a,b,c,congrArg (fun z : ℤ ↦ v*z) row]

theorem block {v : ℤ} (unit : |v| = 1) {H i t : ℕ} (inside : i < H)
    (loc : i*H ≤ t ∧ t ≤ (i+1)*H) :
    (∑ n ∈ Ioc (i*H) ((i+1)*H), (v*walk n).toNat) ≤ H*(3*H+charge v H t) := by
  have h := sum_le_card_nsmul (Ioc (i*H) ((i+1)*H)) (fun n ↦ (v*walk n).toNat)
    (3*H+charge v H t) (fun n hn ↦ in_block unit inside (mem_Ioc.mp hn).1.le
      (mem_Ioc.mp hn).2 loc.1 loc.2)
  simpa only [Nat.card_Ioc,Nat.succ_mul,Nat.add_sub_cancel_left,smul_eq_mul] using h

theorem reduce {v : ℤ} (unit : |v| = 1) {H : ℕ} {atBlock : ℕ → ℕ} (ok : Inside H atBlock) :
    side v (H^2) ≤ 3*H^3 + H*bill v H atBlock := by
  have before (j : ℕ) (le : j ≤ H) : side v (j*H) ≤
      3*j*H^2 + H*(∑ i ∈ range j, charge v H (atBlock i)) := by
    induction j with
    | zero => simp [side]
    | succ j ih =>
      have old := ih (by omega)
      have h := block unit le (ok j le)
      unfold side at old ⊢
      rw [← sum_Ioc_consecutive _ (Nat.zero_le (j*H)) (Nat.mul_le_mul_right H (Nat.le_succ j)),
        sum_range_succ]
      exact (Nat.add_le_add old h).trans_eq (by ring)
  exact (show side v (H^2) = side v (H*H) by rw [sq]).le.trans
    ((before H le_rfl).trans_eq (by unfold bill;ring))

def SquareBudget (C : ℕ) : Prop :=
  ∀ K : ℕ, ∃ H ≥ K, ∃ (v : ℤ) (atBlock : ℕ → ℕ),
    |v| = 1 ∧ Inside H atBlock ∧ bill v H atBlock ≤ C*H^2

theorem rh_of_grid {C : ℕ} (cheapGrid : SquareBudget C) : _root_.RiemannHypothesis := by
  apply rh_of_cheaper (C:=(3+C)^2)
  intro K
  obtain ⟨H,late,v,atBlock,unit,ok,pay⟩ := cheapGrid K
  have cost : cheap (H^2) ≤ side v (H^2) := by
    rcases (abs_eq (by decide : (0:ℤ) ≤ 1)).mp unit with rfl|rfl
    · exact min_le_left ..
    · exact min_le_right ..
  have h : cheap (H^2) ≤ (3+C)*H^3 :=
    (cost.trans (reduce unit ok)).trans ((Nat.add_le_add_left (Nat.mul_le_mul_left H pay) _).trans_eq
      (by ring))
  exact ⟨H^2,late.trans (Nat.le_self_pow (by decide) _),
    (Nat.pow_le_pow_left h 2).trans_eq (by ring)⟩

end CleanPeaches.SquareGrid
