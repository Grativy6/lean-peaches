import clients.ColorAverage

/-! The square test reduces to an upper bound for the squared edge
imbalances of one coloring over the whole grid. -/
namespace CleanPeaches.ParityGraph
open Finset

def graphs (H t : ℕ) := edges H ((t+1)*H)

def energy (H : ℕ) (S : Finset ℕ) : ℕ :=
  ∑ t ∈ range H, (imbalance (graphs H t) S).natAbs ^ 2

def totalEdges (H : ℕ) := ∑ t ∈ range H, (graphs H t).card

def colors (H : ℕ) := (labels H).powerset

theorem colors_card (H : ℕ) : (colors H).card = 2^H := by
  simp [colors,labels]

theorem valid (H : ℕ) : actual H ∈ colors H := mem_powerset.mpr (filter_subset _ _)

theorem exact_mean (H : ℕ) :
    ∑ S ∈ colors H, energy H S = 2^H * totalEdges H := by
  rw [← colors_card,energy_sum]
where
  energy_sum : (∑ S ∈ colors H, energy H S) = (colors H).card * totalEdges H := by
    unfold energy totalEdges
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun t _ ↦ ?_
    apply Int.ofNat_inj.mp
    rw [Nat.cast_sum,Nat.cast_mul]
    simp only [Nat.cast_pow,Int.natCast_natAbs,sq_abs]
    exact mean_square H _

theorem total_le (H : ℕ) : totalEdges H ≤ H^3 := by
  have count (t : ℕ) (_ : t ∈ range H) : (graphs H t).card ≤ H^2 := by
    unfold graphs edges
    apply (card_filter_le ..).trans
    simp [card_product,labels,sq]
  apply (sum_le_card_nsmul _ _ _ count).trans_eq
  rw [card_range,smul_eq_mul];ring

theorem some_coloring (H : ℕ) : ∃ S ∈ colors H, energy H S ≤ totalEdges H := by
  apply exists_le_of_sum_le (g:=fun _ ↦ totalEdges H) ⟨actual H,valid H⟩
  rw [sum_const,smul_eq_mul,colors_card,exact_mean]

def variation (H : ℕ) := ∑ t ∈ range H, (imbalance (graphs H t) (actual H)).natAbs

theorem square (H : ℕ) : variation H ^ 2 ≤ H*energy H (actual H) := by
  simpa only [one_mul,one_pow,sum_const,card_range,smul_eq_mul,mul_one,variation,energy]
    using sum_mul_sq_le_sq_mul_sq (range H) (fun _ ↦ (1:ℕ))
      (fun t ↦ (imbalance (graphs H t) (actual H)).natAbs)

def side (H : ℕ) (v : ℤ) := ∑ t ∈ range H, (v*imbalance (graphs H t) (actual H)).toNat

def cheaper (H : ℕ) := min (side H 1) (side H (-1))

theorem bit_bound {v : ℤ} (unit : |v| = 1) (H : ℕ) :
    BinaryMatrix.bill v H ≤ H^2 + 2*side H v := by
  have h (t : ℕ) (_ : t ∈ range H) :
      BinaryMatrix.charge v H ((t+1)*H) ≤ H + 2*(v*imbalance (graphs H t) (actual H)).toNat := by
    let n := (t+1)*H
    have d := loops H n
    have e : v*diag H n ≤ H := by
      apply (le_abs_self _).trans
      rw [abs_mul,unit,one_mul,abs_of_nonneg d.1];exact d.2
    have lift : v*score H n ≤ (↑(v*score H n).toNat:ℤ) := Int.toNat_le.mp le_rfl
    change (v*BinaryMatrix.read H n).toNat ≤ H + 2*(v*score H n).toNat
    rw [Int.toNat_le,split,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [lift,e]
  apply (sum_le_sum h).trans_eq
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,←mul_sum,side,sq]

theorem smaller (H : ℕ) : BinaryMatrix.cost H ≤ H^2 + 2*cheaper H := by
  unfold cheaper BinaryMatrix.cost
  rcases le_total (side H 1) (side H (-1)) with h|h
  · rw [min_eq_left h]
    exact (min_le_left ..).trans (bit_bound (by decide) H)
  · rw [min_eq_right h]
    exact (min_le_right ..).trans (bit_bound (by decide) H)

theorem rh_of_side {C : ℕ} (cheap : ∀ K : ℕ, ∃ H ≥ K, cheaper H ≤ C*H^2) :
    _root_.RiemannHypothesis := by
  apply BinaryMatrix.rh_of_bits (C:=1+2*C)
  intro K
  obtain ⟨H,le,low⟩ := cheap K
  exact ⟨H,le,(smaller H).trans ((Nat.add_le_add_left
    (Nat.mul_le_mul_left 2 low) _).trans_eq (by ring))⟩

theorem rh_of_energy {C : ℕ} (cheap : ∀ K : ℕ, ∃ H ≥ K, energy H (actual H) ≤ C*H^3) :
    _root_.RiemannHypothesis := by
  apply rh_of_side (C:=C+1)
  intro K
  obtain ⟨H,le,low⟩ := cheap K
  have cap : variation H ≤ (C+1)*H^2 := by
    apply (sq_le_sq₀ (by omega : 0 ≤ variation H) (by omega : 0 ≤ (C+1)*H^2)).mp
    apply (square H).trans
    apply (Nat.mul_le_mul_left _ low).trans
    have e : C ≤ (C+1)^2 := by nlinarith
    exact (show H*(C*H^3) = C*(H^2)^2 by ring).le.trans (by rw [mul_pow];gcongr)
  refine ⟨H,le,(min_le_left ..).trans (le_trans ?_ cap)⟩
  unfold side variation
  apply sum_le_sum
  intro i _
  rw [one_mul,Int.toNat_le,Int.natCast_natAbs]
  exact le_abs_self _

end CleanPeaches.ParityGraph
