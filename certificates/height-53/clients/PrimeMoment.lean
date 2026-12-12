import clients.PrimeSigns

/-! Enlarge a graph to the full ordered product of its squarefree
labels. Monomials remain characters of the prime signs, even when
the endpoints have many common factors. -/
namespace CleanPeaches.PrimeSigns
open Finset SignMoments

theorem sign_char (i : ℕ) : Character (fun S ↦ value S i) := by
  unfold value
  generalize i.primeFactors = T
  induction T using Finset.induction_on with
  | empty => simp only [prod_empty];exact ⟨rfl,fun _ ↦ Or.inl fun _ ↦ rfl⟩
  | insert p T no ih =>
    simp only [prod_insert no]
    exact multiply (single p) ih

theorem permute {H d : ℕ} (mem : d ∈ primes H) (F : Finset ℕ → ℤ) :
    ∑ S ∈ masks H, F (ParityGraph.flip d S) = ∑ S ∈ masks H, F S := by
  have valid (S : Finset ℕ) (hs : S ∈ masks H) : ParityGraph.flip d S ∈ masks H :=
    mem_powerset.mpr (symmDiff_subset_union.trans
      (union_subset (mem_powerset.mp hs) (singleton_subset_iff.mpr mem)))
  exact sum_nbij' (ParityGraph.flip d) (ParityGraph.flip d) valid valid
    (fun S _ ↦ ParityGraph.flip_flip d S) (fun S _ ↦ ParityGraph.flip_flip d S) (fun _ _ ↦ rfl)

theorem positive {w : Finset ℕ → ℤ} (ch : Character w) (H : ℕ) :
    0 ≤ ∑ S ∈ masks H, w S := by
  by_cases fixed : ∀ d ∈ primes H, ∀ S, w (ParityGraph.flip d S) = w S
  · have eq (S : Finset ℕ) (h : S ⊆ primes H) : w S = 1 := by
      induction S using Finset.induction_on with
      | empty => exact ch.1
      | insert i S outside ih =>
        have e : ParityGraph.flip i S = insert i S := by
          ext j
          by_cases same : j=i <;> simp [ParityGraph.flip,mem_symmDiff,same,outside]
        obtain ⟨hi,hs⟩ := insert_subset_iff.mp h
        rw [← e,fixed i hi,ih hs]
    exact sum_nonneg fun S h ↦ zero_le_one.trans_eq (eq S (mem_powerset.mp h)).symm
  push Not at fixed
  obtain ⟨d,hd,s,bad⟩ := fixed
  have neg := (ch.2 d).resolve_left (fun h ↦ bad (h s))
  have h := permute hd w
  simp only [neg,sum_neg_distrib] at h
  omega

def total (H : ℕ) (S : Finset ℕ) := ∑ i ∈ active H, value S i

theorem safe {m : ℕ} (w : Fin m → ParityGraph.Edge) :
    Character (fun S ↦ ∏ i, edge S (w i)) := by
  have general (X : Finset (Fin m)) : Character (fun S ↦ ∏ i ∈ X, edge S (w i)) := by
    induction X using Finset.induction_on with
    | empty => simp only [prod_empty];exact ⟨rfl,fun _ ↦ Or.inl fun _ ↦ rfl⟩
    | insert i X no ih =>
      simp only [prod_insert no]
      exact multiply (multiply (sign_char (w i).1) (sign_char (w i).2)) ih
  exact general univ

theorem complete (H : ℕ) (S : Finset ℕ) :
    imbalance ((active H) ×ˢ (active H)) S = total H S ^ 2 := by
  rw [imbalance,total,sq,sum_product,sum_mul_sum]
  rfl

theorem dominate (H n k : ℕ) :
    (∑ S ∈ masks H, imbalance (ParityGraph.edges H n) S ^ k) ≤
      ∑ S ∈ masks H, total H S ^ (2*k) := by
  have sub : Fintype.piFinset (fun _ : Fin k ↦ ParityGraph.edges H n) ⊆
      Fintype.piFinset (fun _ : Fin k ↦ active H ×ˢ active H) := by
    intro w hw
    exact Fintype.mem_piFinset.mpr fun j ↦ mem_product.mpr (active_edge (Fintype.mem_piFinset.mp hw j))
  simp only [pow_mul,← complete,imbalance,sum_pow']
  rw [sum_comm,sum_comm (s:=masks H)]
  apply sum_le_sum_of_subset_of_nonneg sub
  exact fun w _ _ ↦ positive (safe w) H

end CleanPeaches.PrimeSigns
