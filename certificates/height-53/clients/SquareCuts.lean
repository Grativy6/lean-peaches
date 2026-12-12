import clients.SquareGrid

/-! No choice of a subset of the H matrix observations can cost more
than keeping all terms of the adverse sign. The maximizing subset is
explicit, so the subset and grid formulations have the same constant. -/
namespace CleanPeaches.SquareGrid
open Finset SquareReading ArithmeticFunction

def cost (H : ℕ) := min (bill 1 H (endpoint H)) (bill (-1) H (endpoint H))

def matrixTotal (H : ℕ) (s : Finset ℕ) : ℤ :=
  ∑ i ∈ Ioc 0 H, ∑ j ∈ Ioc 0 H,
    moebius i * moebius j * ∑ t ∈ s, ((endpoint H t / (i*j):ℕ):ℤ)

theorem contract (H : ℕ) (s : Finset ℕ) :
    matrixTotal H s = ∑ t ∈ s, square H (endpoint H t) := by
  unfold matrixTotal square form
  simp only [mul_sum]
  rw [sum_comm (s:=s)]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

def adverse (v : ℤ) (H : ℕ) :=
  (range H).filter (fun i ↦ 0 < -v*square H (endpoint H i))

theorem worst (v : ℤ) (H : ℕ) :
    -v*matrixTotal H (adverse v H) = (bill v H (endpoint H):ℤ) := by
  rw [contract,adverse,mul_sum,sum_filter,bill,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  unfold charge
  split <;> omega

theorem every {s : Finset ℕ} {H : ℕ} (sub : s ⊆ range H) (v : ℤ) :
    -v*matrixTotal H s ≤ (bill v H (endpoint H):ℤ) := by
  rw [contract,mul_sum,bill,Nat.cast_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ ↦ by positivity :
    ∀ i ∈ range H, i ∉ s → 0 ≤ (charge v H (endpoint H i):ℤ)))
  exact sum_le_sum fun _ _ ↦ Int.toNat_le.mp le_rfl

theorem cost_le {H B : ℕ} :
    cost H ≤ B ↔ ∃ v : ℤ, |v| = 1 ∧ ∀ s ⊆ range H, -v*matrixTotal H s ≤ B := by
  constructor
  · intro h
    rcases min_le_iff.mp h with low|low
    · exact ⟨1,by decide,fun _ sub ↦ (every sub 1).trans (by exact_mod_cast low)⟩
    · exact ⟨-1,by decide,fun _ sub ↦ (every sub (-1)).trans (by exact_mod_cast low)⟩
  rintro ⟨v,unit,h⟩
  have p := h (adverse v H) (filter_subset _ _)
  rw [worst] at p
  have ok : bill v H (endpoint H) ≤ B := by exact_mod_cast p
  rcases (abs_eq (by decide : (0:ℤ) ≤ 1)).mp unit with rfl|rfl
  · exact (min_le_left ..).trans ok
  · exact (min_le_right ..).trans ok

theorem rh_of_cost {C : ℕ} (h : ∀ K : ℕ, ∃ H ≥ K, cost H ≤ C * H^2) :
    _root_.RiemannHypothesis := by
  apply rh_of_grid (C:=C)
  intro K
  obtain ⟨H,late,small⟩ := h K
  rcases min_le_iff.mp small with left|right
  · exact ⟨H,late,1,endpoint H,by decide,endpoints _,left⟩
  · exact ⟨H,late,-1,endpoint H,by decide,endpoints _,right⟩

theorem rh_of_subsets {C : ℕ} (h : ∀ K : ℕ, ∃ H ≥ K, ∃ v : ℤ, |v| = 1 ∧
    ∀ s ⊆ range H, -v*matrixTotal H s ≤ (C:ℤ)*H^2) : _root_.RiemannHypothesis := by
  apply rh_of_cost (C:=C)
  intro K
  obtain ⟨H,late,v,unit,all⟩ := h K
  exact ⟨H,late,cost_le.mpr ⟨v,unit,fun s sub ↦ by push_cast; exact all s sub⟩⟩

end CleanPeaches.SquareGrid
