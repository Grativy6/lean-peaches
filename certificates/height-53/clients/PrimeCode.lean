import clients.PrimeTurnPrice

/-! Compute the prime key with a gcd. Its product is squarefree and
equals ij/gcd(i,j)^2 for every retained edge. -/
namespace CleanPeaches.PrimeSigns
open Finset

def number (e : Edge) := e.1*e.2/(e.1.gcd e.2)^2

theorem product_code {i j : ℕ} (p : Squarefree i) (q : Squarefree j) :
    ∏ d ∈ key (i,j), d = number (i,j) := by
  have h := Nat.primeFactors_gcd p.ne_zero q.ne_zero
  have g : Squarefree (i.gcd j) := p.squarefree_of_dvd (Nat.gcd_dvd_left _ _)
  have prod : ∏ d ∈ i.primeFactors ∩ j.primeFactors, d = i.gcd j := by
    rw [← h,Nat.prod_primeFactors_of_squarefree g]
  have cut : key (i,j) = (i.primeFactors ∪ j.primeFactors) \ (i.primeFactors ∩ j.primeFactors) := by
    ext
    simp [key,mem_symmDiff]
    tauto
  have fact : ((∏ d ∈ key (i,j), d) * i.gcd j)*i.gcd j = i*j := by
    rw [cut,←prod,prod_sdiff (f:=fun d ↦ d)
      (show i.primeFactors ∩ j.primeFactors ⊆ i.primeFactors ∪ j.primeFactors
        from inter_subset_left.trans subset_union_left),prod_union_inter,
      Nat.prod_primeFactors_of_squarefree p,Nat.prod_primeFactors_of_squarefree q]
  rw [mul_assoc,←sq] at fact
  change _ = i*j/(i.gcd j)^2
  rw [← fact,Nat.mul_div_cancel _ (pow_pos (Nat.pos_of_ne_zero g.ne_zero) 2)]

theorem factors {H n : ℕ} {e : Edge} (he : e ∈ ParityGraph.edges H n) :
    (number e).primeFactors = key e := by
  have e₁ := (mem_filter.mp (active_edge he).1).2
  have e₂ := (mem_filter.mp (active_edge he).2).2
  have code : (∏ d ∈ key e, d) = number e := product_code e₁ e₂
  rw [← code]
  exact Nat.primeFactors_prod fun _ h ↦ (mem_filter.mp (key_small he h)).2

theorem key_iff {H n : ℕ} {e f : Edge}
    (he : e ∈ ParityGraph.edges H n) (hf : f ∈ ParityGraph.edges H n) :
    key e = key f ↔ number e = number f := by
  constructor
  · intro eq
    have p (a : Edge) (ha : a ∈ ParityGraph.edges H n) :
        ∏ d ∈ key a, d = number a :=
      product_code (mem_filter.mp (active_edge ha).1).2 (mem_filter.mp (active_edge ha).2).2
    rw [← p e he,← p f hf,eq]
  · intro eq
    rw [← factors he,← factors hf,eq]

theorem by_number (H n : ℕ) :
    equalKeys (ParityGraph.edges H n) =
      ∑ e ∈ ParityGraph.edges H n, ∑ f ∈ ParityGraph.edges H n,
        if number e = number f then 1 else 0 := by
  apply sum_congr rfl
  intro e he
  apply sum_congr rfl
  intro f hf
  simp only [key_iff he hf]

end CleanPeaches.PrimeSigns
