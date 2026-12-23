import CentralCost

noncomputable section
namespace Stripes.Center

variable {a k : ℕ} {C h i γ : ℤ}

/-- The order conditions used at a three-to-zero transition.
    The moment interpretation of the disk index is a separate step. -/
structure Tests (a k : ℕ) (C i γ : ℤ) : Prop where
  low : a ≤ k
  large : 16 ≤ k
  depth : 0 ≤ i
  constant : C=(a:ℤ)+(k.choose a).factorization 2
  price : 3*i+γ ≤ C
  limit : C ≤ 3*i+γ+2
  linear : High (moment a k 1) (C-i)
  quadratic : High (moment a k 2) (i+γ)
  left : High (moment a k 2) (C-2*i-1)

def Offset (k a : ℕ) : ℚ := ((2*k+1:ℕ):ℚ)-a

theorem cancel_square (g : Tests a k C i γ) (dist : Exact (Offset k a) h) (past : h ≤ i) :
    High (mixed a k (2*k+1)) (i-h+γ) := by
  have center := central_dominates g.low g.large
  rw [← g.constant] at center
  have pole := (weight g.low).div dist
  rw [← g.constant] at pole
  have price := g.price
  have start := g.depth
  have pos : 0 ≤ h := by
    have eq : Offset k a=((2*k+1-a:ℕ):ℚ) := by
      rw [Offset,Nat.cast_sub (by have := g.low;omega : a ≤ 2*k+1)]
    have val := dist.eq
    rw [eq,nat_cost] at val
    omega
  have bound := (center.of_le (show i+h+γ ≤ C+1 by omega)).sub
    (((pole.high.of_le (by omega)).add (g.linear.of_le (by omega))).sub
      ((dist.high.mul g.quadratic).of_le (by omega)))
  have same := shift g.low (by omega : k < 2*k+1)
  change moment (2*k+1) k 1 = (w k a:ℚ)/Offset k a + moment a k 1 -
    Offset k a*moment a k 2 + (Offset k a)^2*mixed a k (2*k+1) at same
  rw [same,add_sub_cancel_left] at bound
  by_cases z : mixed a k (2*k+1)=0
  · exact Or.inl z
  have e := bound.resolve_left (mul_ne_zero dist.sq.ne z)
  rw [padicValRat.mul dist.sq.ne z,dist.sq.eq] at e
  exact Or.inr (by omega)

theorem early_impossible {b : ℤ} (g : Tests a k C i γ) (dist : Exact (Offset k a) h)
    (price : Exact (mixed a k (2*k+1)) b) {D : ℤ}
    (tall : 6*D < i) (ordinary : 0 ≤ D) (level : -3*D ≤ γ) (cheap : b ≤ 0) :
    D < h := by
  by_contra! small
  have := price.le (cancel_square g dist (by omega))
  omega

theorem turn (g : Tests a k C i γ) (dist : Exact (Offset k a) h)
    (price : Exact (mixed a k (2*k+1)) γ) : h=i := by
  rcases lt_or_ge h i with lt|ge
  · have := price.le (cancel_square g dist lt.le)
    omega
  by_contra ne
  have center := central_dominates g.low g.large
  rw [← g.constant] at center
  have pole := (weight g.low).div dist
  rw [← g.constant] at pole
  have start := g.depth
  have limit := g.limit
  have eq := shift g.low (by omega : k < 2*k+1)
  change moment (2*k+1) k 1 = (w k a:ℚ)/Offset k a + moment a k 1 -
    Offset k a*moment a k 2 + (Offset k a)^2*mixed a k (2*k+1) at eq
  have bound := (((center.of_le (show C-i ≤ C+1 by omega)).sub
    ((dist.sq.high.mul price.high).of_le (by omega))).add
      ((dist.high.mul g.left).of_le (by omega))).sub g.linear
  rw [eq,add_sub_cancel_right,sub_add_cancel,add_sub_cancel_right] at bound
  have := pole.le bound
  omega

/-- One entry at A alone determines the order of the mixed sum. -/
theorem unique_term {A : ℕ} {p : ℤ} (old : A ≤ k) (lt : A < a)
    (winner : Exact ((w k A:ℚ)/(((a:ℚ)-A)^2*Offset k A)) p)
    (others : ∀ j ≤ k, j ≠ a → j ≠ A →
      High ((w k j:ℚ)/(((a:ℚ)-j)^2*Offset k j)) (p+1)) :
    Exact (mixed a k (2*k+1)) p := by
  have m : A ∈ (Finset.range (k+1)).erase a :=
    Finset.mem_erase.mpr ⟨lt.ne,Finset.mem_range_succ_iff.mpr old⟩
  unfold mixed
  rw [← Finset.sum_erase_add _ _ m,add_comm]
  apply winner.add
  apply High.sum
  intro j hj
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
  obtain ⟨diff,lo⟩ := Finset.mem_erase.mp mem
  exact others j (Finset.mem_range_succ_iff.mp lo) diff ne

end Stripes.Center
