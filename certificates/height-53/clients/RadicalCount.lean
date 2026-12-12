import clients.PrimeWords

/-! Count the surviving words by the product of their distinct primes.
The constant depends only on the moment. The deliberately large split
point keeps all inequalities integral. -/
namespace CleanPeaches.PrimeSigns
open Finset

def threshold (k : ℕ) := 2^(4*k*(2*k))
def factor (k : ℕ) := (2^threshold k)^(4*k)

def kept (H k : ℕ) := (words H (4*k)).filter fun w ↦ (∑ S ∈ masks H, reading w S) ≠ 0

theorem choices {H n k : ℕ} (kp : 0 < k) (np : 0 < n) (bound : n ≤ H^(2*k)) :
    (2^n.primeFactors.card)^(4*k) ≤ factor k * H := by
  let U := n.primeFactors.filter fun p ↦ threshold k ≤ p
  let V := n.primeFactors.filter fun p ↦ ¬ threshold k ≤ p
  have partition : U.card + V.card = n.primeFactors.card := card_filter_add_card_filter_not _
  have small : V.card ≤ threshold k := by
    rw [← card_range (threshold k)]
    exact card_le_card fun p h ↦ mem_range.mpr (lt_of_not_ge (mem_filter.mp h).2)
  have high : threshold k ^ U.card ≤ n := by
    apply (pow_card_le_prod U (fun p ↦ p) _ (fun p hp ↦ (mem_filter.mp hp).2)).trans
    refine le_trans ?_ (Nat.le_of_dvd np (Nat.prod_primeFactors_dvd _))
    apply prod_le_prod_of_subset_of_one_le (filter_subset _ _)
    exact fun _ hp _ ↦ (Nat.mem_primeFactors.mp hp).1.pos
  have large : (2^U.card)^(4*k) ≤ H := by
    apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by positivity : 2*k ≠ 0)).mp
    apply le_trans _ (high.trans bound)
    rw [threshold,← pow_mul,← pow_mul,←pow_mul]
    exact le_of_eq (by ring)
  rw [← partition,pow_add,mul_pow,mul_comm]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left
    (Nat.pow_le_pow_right (by decide : 0 < 2) small) _) large

theorem range_bound {H k : ℕ} :
    Set.MapsTo radical (kept H k : Set (Fin (4*k) → ℕ)) (Ioc 0 (H^(2*k)) : Finset ℕ) := by
  intro w hw
  obtain ⟨ok,left⟩ := mem_filter.mp hw
  apply mem_Ioc.mpr
  refine ⟨radical_pos w,(sq_le_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp ?_⟩
  rw [←pow_mul,show 2*k*2 = 4*k by ring]
  exact size_limit ok left

theorem fiber (H k n : ℕ) :
    ((kept H k).filter fun w ↦ radical w = n).card ≤ (2^n.primeFactors.card)^(4*k) := by
  let codes := Fintype.piFinset (fun _ : Fin (4*k) ↦ n.primeFactors.powerset)
  let map := fun w : Fin (4*k) → ℕ ↦ fun i ↦ (w i).primeFactors
  have lands : Set.MapsTo map (↑((kept H k).filter fun w ↦ radical w = n)) ↑codes := by
    intro w hw
    obtain ⟨_,eq⟩ := mem_filter.mp hw
    apply Fintype.mem_piFinset.mpr
    intro i
    apply mem_powerset.mpr
    change (w i).primeFactors ⊆ n.primeFactors
    rw [← eq,radical_factors]
    exact includes w i
  have restore (w : Fin (4*k) → ℕ) (hw : w ∈ (kept H k).filter fun w ↦ radical w = n)
      (i : Fin (4*k)) : (∏ p ∈ map w i, p) = w i :=
    Nat.prod_primeFactors_of_squarefree (mem_filter.mp (Fintype.mem_piFinset.mp
      (mem_filter.mp (mem_filter.mp hw).1).1 i)).2
  have inj : Set.InjOn map (↑((kept H k).filter fun w ↦ radical w = n)) := by
    intro v hv w hw eq
    funext i
    rw [← restore v hv i,← restore w hw i,eq]
  apply (card_le_card_of_injOn map lands inj).trans_eq
  simp [codes,Fintype.card_piFinset]

theorem count_kept (H : ℕ) {k : ℕ} (kp : 0 < k) :
    (kept H k).card ≤ factor k * H^(2*k+1) := by
  rw [card_eq_sum_card_fiberwise range_bound]
  have each (n : ℕ) (hn : n ∈ Ioc 0 (H^(2*k))) :=
    (fiber H k n).trans (choices kp (mem_Ioc.mp hn).1 (mem_Ioc.mp hn).2)
  apply (sum_le_card_nsmul _ _ _ each).trans_eq
  rw [Nat.card_Ioc,Nat.sub_zero,smul_eq_mul,pow_succ]
  ring

end CleanPeaches.PrimeSigns
