import Ordered

namespace Window.Narrow
open Finset Window.K Window.Warning Window.Block

-- Here the observer is given the degree bound, but the binomial
-- coefficients a are unknown. This is a larger family than ways.
def series (k : ℕ) (a : ℕ → ℕ) (n : ℕ) :=
  ∑ j ∈ range (k+1), a j * n.choose j

theorem diagonal {k n : ℕ} (le : n≤k) (a : ℕ → ℕ) :
    series k a n = (∑ j ∈ range n, a j*n.choose j) + a n := by
  rw [series,←sum_subset (show range (n+1) ⊆ range (k+1) from
    range_mono (Nat.succ_le_succ le)) (by
      intro i _ h
      rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range] at h;omega : n < i),mul_zero]),
    sum_range_succ,Nat.choose_self,mul_one]

theorem congr_sum {a b : ℕ → ℕ} {m : ℕ} (n d : ℕ)
    (eq : ∀ i<d, a i ≡ b i [MOD m]) :
    (∑ j ∈ range d, a j*n.choose j) ≡ (∑ j ∈ range d, b j*n.choose j) [MOD m] := by
  induction d with
  | zero => exact Nat.ModEq.refl _
  | succ d ih =>
    rw [sum_range_succ,sum_range_succ]
    exact (ih fun i h => eq i (by omega)).add ((eq _ (by omega)).mul_right _)

theorem coefficients {a b : ℕ → ℕ} {k m : ℕ}
    (eq : ∀ n≤k, series k a n ≡ series k b n [MOD m]) :
    ∀ n≤k, a n ≡ b n [MOD m] := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro le
    have u := eq n le
    rw [diagonal le,diagonal le] at u
    exact (congr_sum n n (fun i l => ih i l (by omega))).add_left_cancel u

def constantTerm (z j : ℕ) := if j=0 then z else 0

theorem constant_sum (k z n : ℕ) : series k (constantTerm z) n=z := by
  simp [series,constantTerm]

theorem steady {a : ℕ → ℕ} {k m z : ℕ}
    (eq : ∀ n≤k, series k a n ≡ z [MOD m]) (n : ℕ) :
    series k a n ≡ z [MOD m] := by
  have h : ∀ i≤k, series k a i ≡ series k (constantTerm z) i [MOD m] := by
    intro i le
    rw [constant_sum]
    exact eq i le
  have u : series k a n ≡ series k (constantTerm z) n [MOD m] :=
    congr_sum _ _ (fun i l => coefficients h i (by omega))
  rwa [constant_sum] at u

def Flat (f : ℕ → ℕ) := ∀ i j, (tag (f i)).1=(tag (f j)).1

theorem prefix_test {a : ℕ → ℕ} {k : ℕ} (pos : ∀ i, 0<series k a i) :
    Flat (series k a) ↔ ∀ n≤k, (tag (series k a n)).1=(tag (series k a 0)).1 := by
  refine ⟨fun h n _ => h n 0,fun h => ?_⟩
  let b := (series k a 0).trailingZeros
  have first (n : ℕ) (le : n≤k) : series k a n ≡ series k a 0 [MOD 2^(b+1)] := by
    have t := true_depth (pos n)
    rw [show (series k a n).trailingZeros=b from h n le] at t
    exact (residue t).trans (residue (true_depth (pos 0))).symm
  have common (n : ℕ) : (tag (series k a n)).1=b := by
    have e := steady first n
    have p := true_depth (pos n)
    have z : HasDepth (series k a 0) b := true_depth (pos 0)
    have l : b ≤ (series k a n).trailingZeros := le_of_not_gt (fun lt => p.2
      (dvd_trans (Nat.pow_dvd_pow _ lt)
       ((e.dvd_iff (Nat.pow_dvd_pow 2 (Nat.le_succ b))).mpr z.1)))
    exact le_antisymm (le_of_not_gt fun lt => z.2 ((e.dvd_iff (dvd_refl _)).mp
      (dvd_trans (Nat.pow_dvd_pow _ lt) p.1))) l
  exact fun i j => (common i).trans (common j).symm

end Window.Narrow
