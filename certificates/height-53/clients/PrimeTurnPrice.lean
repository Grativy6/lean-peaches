import clients.PrimeAverage

/-! Price an ordered pair of edges by dividing its character by twice
the number of affected primes. A constant character costs zero. -/
namespace CleanPeaches.PrimeSigns
open Finset

def turn (H : ℕ) (F : Finset ℕ → ℚ) (S : Finset ℕ) :=
  ∑ p ∈ primes H, (F S - F (ParityGraph.flip p S))

def perPrime (D S : Finset ℕ) : ℚ := (char S D:ℚ)/(2*D.card)

def priceAt (G : Finset Edge) (S : Finset ℕ) :=
  ∑ e ∈ G, ∑ f ∈ G, perPrime (diff e f) S

def price (H : ℕ) (S : Finset ℕ) := ∑ t ∈ range H, priceAt (ParityGraph.graphs H t) S

def gain (H : ℕ) (S : Finset ℕ) (p : ℕ) := price H S - price H (ParityGraph.flip p S)

theorem turn_sum {α : Type*} (H : ℕ) (F : α → Finset ℕ → ℚ) (L : Finset α) (S : Finset ℕ) :
    turn H (fun R ↦ ∑ i ∈ L, F i R) S = ∑ i ∈ L, turn H (F i) S := by
  simp only [turn,←sum_sub_distrib]
  rw [sum_comm]

theorem once (D S : Finset ℕ) (p : ℕ) :
    perPrime D S - perPrime D (ParityGraph.flip p S) =
      if p ∈ D then (char S D:ℚ)/D.card else 0 := by
  unfold perPrime
  rw [toggled]
  by_cases h : p ∈ D
  · have z := card_pos.mpr (show D.Nonempty from ⟨p,h⟩)
    rw [ite_eq_left h,ite_eq_left h,Int.cast_neg]
    field_simp
    ring
  rw [ite_eq_right h,ite_eq_right h,sub_self]

theorem contract {H n : ℕ} {e f : Edge} (he : e ∈ ParityGraph.edges H n)
    (hf : f ∈ ParityGraph.edges H n) (S : Finset ℕ) :
    turn H (perPrime (diff e f)) S =
      ((edge S e:ℚ)*edge S f - if key e = key f then 1 else 0) := by
  rw [← Int.cast_mul,pair_char,turn]
  simp only [once,sum_ite_mem,inter_eq_right.mpr (diff_small he hf),
    sum_const,nsmul_eq_mul]
  by_cases same : key e = key f
  · have z : diff e f = ∅ := symmDiff_eq_empty.mpr same
    simp [z,char,same]
  rw [ite_eq_right same,sub_zero]
  have ne : (diff e f).card ≠ 0 := card_ne_zero.mpr
    (ne_empty_iff_nonempty.mp (fun h ↦ same (symmDiff_eq_empty.mp h)))
  exact mul_div_cancel₀ _ (by exact_mod_cast ne)

theorem graph_price (H n : ℕ) (S : Finset ℕ) :
    turn H (priceAt (ParityGraph.edges H n)) S =
      ((imbalance (ParityGraph.edges H n) S:ℚ)^2 - equalKeys (ParityGraph.edges H n)) := by
  let G := ParityGraph.edges H n
  unfold priceAt
  rw [turn_sum H (fun e R ↦ ∑ f ∈ G, perPrime (diff e f) R)]
  have each (e : Edge) (he : e ∈ G) :
      turn H (fun R ↦ ∑ f ∈ G, perPrime (diff e f) R) S =
        ∑ f ∈ G, ((edge S e:ℚ)*edge S f - if key e = key f then 1 else 0) := by
    rw [turn_sum H (fun f ↦ perPrime (diff e f))]
    exact sum_congr rfl fun _ hf ↦ contract he hf S
  rw [sum_congr rfl each]
  simp only [sum_sub_distrib,imbalance,Int.cast_sum,sq,sum_mul_sum,equalKeys,Nat.cast_sum,
    Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rfl

theorem identity (H : ℕ) (S : Finset ℕ) :
    ∑ p ∈ primes H, gain H S p = (energy H S:ℚ) - average H := by
  change turn H (price H) S = _
  unfold price
  rw [turn_sum H (fun t ↦ priceAt (ParityGraph.graphs H t))]
  simp only [ParityGraph.graphs,graph_price,energy,average,Nat.cast_sum,Nat.cast_pow,
    sum_sub_distrib]
  simp only [← Int.cast_natCast (R:=ℚ),Int.natCast_natAbs,Int.cast_abs,sq_abs]

theorem signed (H : ℕ) :
    ∑ p ∈ primes H, gain H (primes H) p = (score H:ℚ) - average H := by
  rw [identity,actual_energy]

theorem rh_of_turns (h : ∀ K : ℕ, ∃ H ≥ K, ∑ p ∈ primes H, gain H (primes H) p ≤ 0) :
    _root_.RiemannHypothesis := by
  apply rh_of_average (C:=1)
  intro K
  obtain ⟨H,late,low⟩ := h K
  rw [signed,sub_nonpos] at low
  exact ⟨H,late,by rw [one_mul];exact_mod_cast low⟩

end CleanPeaches.PrimeSigns
