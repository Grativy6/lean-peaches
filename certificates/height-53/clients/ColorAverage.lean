import clients.ParityGraph

/-! The exact mean over sign choices on the retained graph.
Recoloring the same vertex in every graph preserves the sample space. -/
namespace CleanPeaches.ParityGraph
open Finset

def flip (d : ℕ) (s : Finset ℕ) := symmDiff s {d}

theorem flip_keeps {H d : ℕ} (mem : d ∈ labels H) {S : Finset ℕ}
    (h : S ∈ (labels H).powerset) : flip d S ∈ (labels H).powerset := by
  apply mem_powerset.mpr
  exact symmDiff_subset_union.trans (union_subset (mem_powerset.mp h) (singleton_subset_iff.mpr mem))

theorem flip_flip (d : ℕ) (S : Finset ℕ) : flip d (flip d S) = S :=
  symmDiff_symmDiff_cancel_right _ _

theorem flipped (d : ℕ) (S : Finset ℕ) (i : ℕ) :
    sign (flip d S) i = if i=d then -sign S i else sign S i := by
  by_cases e : i=d
  · subst i
    by_cases z : d ∈ S <;> simp [flip,mem_symmDiff,sign,z]
  · simp [flip,mem_symmDiff,sign,e]

theorem reverse {d : ℕ} {e f : Edge} (hit : d=e.1 ∨ d=e.2) (miss : d ≠ f.1 ∧ d ≠ f.2)
    (order : e.1 < e.2) (S : Finset ℕ) :
    product (flip d S) e * product (flip d S) f = -(product S e * product S f) := by
  unfold product
  rw [flipped,flipped,flipped,flipped,ite_eq_right miss.1.symm,ite_eq_right miss.2.symm]
  rcases hit with rfl|rfl <;> simp [order.ne,order.ne.symm]

theorem cancel {H d : ℕ} {e f : Edge} (mem : d ∈ labels H)
    (hit : d=e.1 ∨ d=e.2) (miss : d ≠ f.1 ∧ d ≠ f.2) (order : e.1 < e.2) :
    ∑ S ∈ (labels H).powerset, product S e * product S f = 0 := by
  let F (S : Finset ℕ) := product S e * product S f
  have alt : (∑ S ∈ (labels H).powerset, F S) = ∑ S ∈ (labels H).powerset, -F S :=
    sum_nbij' (flip d) (flip d) (fun _ ↦ flip_keeps mem) (fun _ ↦ flip_keeps mem)
      (fun S _ ↦ flip_flip d S) (fun S _ ↦ flip_flip d S)
      (fun S _ ↦ by unfold F;rw [reverse hit miss order,neg_neg])
  rw [sum_neg_distrib] at alt
  unfold F at alt
  linarith only [alt]

theorem orthogonal {H n : ℕ} {e f : Edge} (a : e ∈ edges H n) (b : f ∈ edges H n) :
    ∑ S ∈ (labels H).powerset, product S e * product S f =
      if e = f then (((labels H).powerset.card:ℕ):ℤ) else 0 := by
  by_cases h : e=f
  · subst f
    simp only [← sq,product_sq,sum_const,nsmul_eq_mul,mul_one,ite_true]
  rw [ite_eq_right h]
  have he := (mem_filter.mp a).2.1
  have hf := (mem_filter.mp b).2.1
  have p := mem_product.mp (mem_filter.mp a).1
  have miss : (e.1 ≠ f.1 ∧ e.1 ≠ f.2) ∨ (e.2 ≠ f.1 ∧ e.2 ≠ f.2) := by
    by_contra! bad
    apply h
    exact Prod.ext (by omega) (by omega)
  rcases miss with m|m
  · exact cancel p.1 (Or.inl rfl) m he
  · exact cancel p.2 (Or.inr rfl) m he

theorem mean_square (H n : ℕ) :
    (∑ S ∈ (labels H).powerset, imbalance (edges H n) S ^ 2) =
      ((labels H).powerset.card:ℤ)*(edges H n).card := by
  have pair (e : Edge) (he : e ∈ edges H n) :
      (∑ S ∈ (labels H).powerset, ∑ f ∈ edges H n, product S e * product S f) =
        ((labels H).powerset.card:ℤ) := by
    rw [sum_comm,sum_congr rfl (fun f hf ↦ orthogonal he hf),sum_ite_eq,ite_eq_left he]
  unfold imbalance
  simp only [sq,sum_mul_sum]
  rw [sum_comm,sum_congr rfl pair,sum_const,nsmul_eq_mul,mul_comm]

end CleanPeaches.ParityGraph
