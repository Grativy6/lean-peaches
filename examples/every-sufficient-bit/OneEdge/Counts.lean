import OneEdge.Graph

/-! Counting arbitrary vertex subsets and arbitrary neighbourhoods. -/
namespace OneEdge
open SimpleGraph Finset Kind Spacer
variable {r : ℕ}

def bit {α : Type} [DecidableEq α] (D : Finset α) (v : α) : ℕ :=
  if v ∈ D then 1 else 0

theorem bit_le {α : Type} [DecidableEq α] (D : Finset α) (v : α) : bit D v ≤ 1 := by
  unfold bit; split <;> omega

theorem card_bits {α : Type} [Fintype α] [DecidableEq α] (D : Finset α) :
    D.card = ∑ v, bit D v := by
  unfold bit
  rw [← Finset.card_filter]
  simp

theorem list_tally {α : Type} [DecidableEq α] (l : List α) (f : α → ℕ)
    (hl : l.Nodup) : (∑ w ∈ l.toFinset, f w) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := List.nodup_cons.mp hl
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hx.1), ih hx.2]
    simp

theorem neighbor_count (on : Bool) (v : V r) (D : Finset (V r)) :
    (D.filter ((graph r on).Adj v)).card = ((nbr on v).map (bit D)).sum := by
  have hf : D.filter ((graph r on).Adj v) =
      ((graph r on).neighborFinset v).filter (· ∈ D) := by
    ext w; simp [and_comm]
  rw [hf, neighbors, Finset.card_filter]
  exact list_tally _ (bit D) (clean on v).of_cons

theorem enumSpacer : (univ : Finset Spacer) = {z1,z2,z3} := rfl
theorem enumKind : (univ : Finset Kind) = {S,a,b,x,h,y,L,M,R,T} := rfl

def mass (f : V r → ℕ) (i : I r) : ℕ :=
  f (c i a) + f (c i b) + f (c i x) + f (c i h) + f (c i y) +
  (f (c i L) + f (c i M)) + (f (c i R) + f (c i T))

theorem split_card (D : Finset (V r)) :
    D.card = bit D (z z1) + bit D (z z2) + bit D (z z3) +
        (∑ i, bit D (c i S)) + ∑ i, mass (bit D) i := by
  rw [card_bits, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have he (i : I r) :
      (∑ k : Kind, bit D (.inr (i,k))) = bit D (c i S) + mass (bit D) i := by
    simp [enumKind, mass, c, Nat.add_assoc]
  simp_rw [he]
  rw [sum_add_distrib]
  simp [enumSpacer, z, Nat.add_assoc]

end OneEdge
