import clients.PrimeRank

/-! The character of an edge is determined by the primes that divide
one endpoint and not the other. Distinct edges can have the same key. -/
namespace CleanPeaches.PrimeSigns
open Finset

abbrev Edge := ParityGraph.Edge

def key (e : Edge) := symmDiff e.1.primeFactors e.2.primeFactors

def diff (e f : Edge) := symmDiff (key e) (key f)

def char (S D : Finset ℕ) := ∏ p ∈ D, ParityGraph.sign S p

theorem key_small {H n : ℕ} {e : Edge} (he : e ∈ ParityGraph.edges H n) :
    key e ⊆ primes H := by
  obtain ⟨a,b⟩ := active_edge he
  have first := contained (mem_Ioc.mp (mem_filter.mp a).1).2
  have second := contained (mem_Ioc.mp (mem_filter.mp b).1).2
  exact symmDiff_subset_union.trans (union_subset first second)

theorem diff_small {H n : ℕ} {e f : Edge}
    (he : e ∈ ParityGraph.edges H n) (hf : f ∈ ParityGraph.edges H n) :
    diff e f ⊆ primes H := symmDiff_subset_union.trans (union_subset (key_small he) (key_small hf))

theorem multiply (S D F : Finset ℕ) : char S D * char S F = char S (symmDiff D F) := by
  have cut : symmDiff D F = (D ∪ F) \ (D ∩ F) := by ext; simp [mem_symmDiff];tauto
  have unit : (∏ p ∈ D ∩ F, ParityGraph.sign S p)^2 = 1 := by
    rw [←prod_pow]
    apply prod_eq_one
    intro p _
    unfold ParityGraph.sign
    split <;> norm_num
  unfold char
  rw [←prod_union_inter,←prod_sdiff (f:=ParityGraph.sign S)
    (show D ∩ F ⊆ D ∪ F from inter_subset_left.trans subset_union_left),mul_assoc,←sq,
    unit,mul_one,cut]

theorem edge_char (S : Finset ℕ) (e : Edge) : edge S e = char S (key e) :=
  multiply S e.1.primeFactors e.2.primeFactors

theorem pair_char (S : Finset ℕ) (e f : Edge) : edge S e * edge S f = char S (diff e f) := by
  rw [edge_char,edge_char,multiply,diff]

theorem toggled (S D : Finset ℕ) (p : ℕ) :
    char (ParityGraph.flip p S) D = if p ∈ D then -char S D else char S D := by
  unfold char
  by_cases mem : p ∈ D
  · rw [ite_eq_left mem,← mul_prod_erase _ _ mem,← mul_prod_erase _ (ParityGraph.sign S) mem,
      ParityGraph.flipped,ite_eq_left rfl,neg_mul]
    congr 2
    apply prod_congr rfl
    intro q hq
    rw [ParityGraph.flipped,ite_eq_right (mem_erase.mp hq).1]
  rw [ite_eq_right mem]
  apply prod_congr rfl
  intro q hq
  rw [ParityGraph.flipped,ite_eq_right (show q ≠ p from fun h ↦ mem (h ▸ hq))]

theorem cancellation {H : ℕ} {D : Finset ℕ} (sub : D ⊆ primes H) (nz : D ≠ ∅) :
    ∑ S ∈ masks H, char S D = 0 := by
  obtain ⟨p,mem⟩ := ne_empty_iff_nonempty.mp nz
  have h := permute (sub mem) (fun S ↦ char S D)
  simp only [toggled,mem,ite_true,sum_neg_distrib] at h
  omega

theorem pair_average {H n : ℕ} {e f : Edge}
    (he : e ∈ ParityGraph.edges H n) (hf : f ∈ ParityGraph.edges H n) :
    ∑ S ∈ masks H, edge S e * edge S f =
      (masks H).card * (if key e = key f then 1 else 0 : ℤ) := by
  simp only [pair_char]
  by_cases eq : key e = key f
  · have z : diff e f = ∅ := Finset.symmDiff_eq_empty.mpr eq
    simp [z,char,eq]
  · rw [ite_eq_right eq,mul_zero]
    exact cancellation (diff_small he hf) fun h ↦ eq (Finset.symmDiff_eq_empty.mp h)

end CleanPeaches.PrimeSigns
