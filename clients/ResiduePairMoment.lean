import clients.PeriodicTail
import clients.ResiduePrice
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.EquivFin

/-! # Pricing two remainder labels over their common period

The squared displacement has a closed form in the two labels and their gcd.
The tail estimate applies the period price to the reciprocal-cell weights
used in the moving-pair worksheet. -/

namespace CleanPeaches.ResiduePairMoment
open Finset

/-- Squared disagreement at one address, before multiplication by the cell width. -/
def squareAt (a b k : ℕ) : ℚ :=
  (((k % a : ℕ) : ℚ) - ((k % b : ℕ) : ℚ)) ^ 2

private theorem sum_blocks (f : ℕ → ℚ) (n width : ℕ) :
    ∑ k ∈ range (n * width), f k =
      ∑ i ∈ range n, ∑ j ∈ range width, f (i * width + j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, sum_range_add, sum_range_succ, ih]

private theorem row_sum (i b : ℕ) :
    ∑ j ∈ range b, ((i : ℚ) - j)^2 =
      (b : ℚ)*i^2 - i*b*(b-1) + b*(b-1)*(2*b-1)/6 := by
  induction b with
  | zero => simp
  | succ b ih => rw [sum_range_succ, ih]; push_cast; ring

private theorem rectangle (a b : ℕ) :
    ∑ i ∈ range a, ∑ j ∈ range b, ((i : ℚ) - j)^2 =
      (a : ℚ)*b*(2*(a : ℚ)^2 + 2*(b : ℚ)^2 - 3*a*b - 1)/6 := by
  induction a with
  | zero => simp
  | succ a ih => rw [sum_range_succ, ih, row_sum]; push_cast; ring

/-- Coprime labels take every ordered pair of residues exactly once. -/
private theorem coprime_sum {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (cop : a.Coprime b) :
    ∑ k ∈ range (a*b), squareAt a b k =
      (a : ℚ)*b*(2*(a : ℚ)^2 + 2*(b : ℚ)^2 - 3*a*b - 1)/6 := by
  let f (k : Fin (a*b)) : Fin a × Fin b :=
    (⟨k.val % a, Nat.mod_lt _ ha⟩, ⟨k.val % b, Nat.mod_lt _ hb⟩)
  have injective : Function.Injective f := by
    intro i j h
    have h₁ : i.val ≡ j.val [MOD a] := congrArg (fun t : Fin a × Fin b ↦ t.1.val) h
    have h₂ : i.val ≡ j.val [MOD b] := congrArg (fun t : Fin a × Fin b ↦ t.2.val) h
    exact Fin.ext (((Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨h₁,h₂⟩).eq_of_lt_of_lt
      i.isLt j.isLt)
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨injective, by simp⟩)
  let g (t : Fin a × Fin b) : ℚ := ((t.1.val : ℚ) - t.2.val)^2
  calc
    _ = ∑ k : Fin (a*b), g (e k) := (Fin.sum_univ_eq_sum_range (squareAt a b) _).symm
    _ = ∑ t : Fin a × Fin b, g t := e.sum_comp g
    _ = ∑ i ∈ range a, ∑ j ∈ range b, ((i : ℚ)-j)^2 := by
      rw [Fintype.sum_prod_type]
      calc
        _ = ∑ i : Fin a, ∑ j ∈ range b, ((i.val : ℚ)-j)^2 := by
          apply sum_congr rfl
          intro i _
          exact Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ ((i.val : ℚ)-j)^2) b
        _ = _ := Fin.sum_univ_eq_sum_range
          (fun i : ℕ ↦ ∑ j ∈ range b, ((i : ℚ)-j)^2) a
    _ = _ := rectangle a b

/-- The common remainder modulo g disappears when the two readings are subtracted. -/
private theorem scaled_mod {u g r : ℕ} (hu : 0 < u) (hr : r < g) (t : ℕ) :
    (t*g+r) % (u*g) = (t%u)*g+r := by
  have small : (t%u)*g+r < u*g := calc
    _ < (t%u+1)*g := by rw [Nat.succ_mul]; omega
    _ ≤ u*g := Nat.mul_le_mul_right g (Nat.mod_lt t hu)
  have expand : t*g+r = (t/u)*(u*g) + ((t%u)*g+r) := calc
    _ = (u*(t/u)+t%u)*g+r := by rw [Nat.div_add_mod]
    _ = _ := by ring
  rw [expand, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt small]

private theorem scaled_sum {u v g : ℕ} (hu : 0 < u) (hv : 0 < v) (cop : u.Coprime v) :
    ∑ k ∈ range ((u*g).lcm (v*g)), squareAt (u*g) (v*g) k =
      (((u*g).lcm (v*g) : ℕ) : ℚ) * meanSquare (u*g) (v*g) := by
  rw [Nat.lcm_mul_right, cop.lcm_eq_mul, sum_blocks]
  have block (t : ℕ) : ∑ r ∈ range g, squareAt (u*g) (v*g) (t*g+r) =
      (g : ℚ)^3 * squareAt u v t := by
    calc
      _ = ∑ _r ∈ range g, (g : ℚ)^2 * squareAt u v t := by
        apply sum_congr rfl
        intro r hr
        simp only [squareAt, scaled_mod hu (mem_range.mp hr), scaled_mod hv (mem_range.mp hr)]
        push_cast
        ring
      _ = _ := by simp; ring
  simp_rw [block]
  rw [← mul_sum, coprime_sum hu hv cop]
  simp only [meanSquare, Nat.gcd_mul_right, cop.gcd_eq_one, one_mul, Nat.cast_mul]
  ring

/-- The mean of the two-label squared disagreement over the least common period,
including equal labels, multiples, and composite labels with any common factor. -/
theorem period_sum {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∑ k ∈ range (a.lcm b), squareAt a b k = (a.lcm b : ℚ) * meanSquare a b := by
  let g := a.gcd b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have da : a/g*g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have db : b/g*g = b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have hu : 0 < a/g := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) hg
  have hv : 0 < b/g := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) hg
  simpa only [da,db] using
    (scaled_sum (g := g) hu hv (Nat.coprime_div_gcd_div_gcd hg))

/-- A cell on the worksheet has width 1/(k(k+1)) at each positive address k. -/
def weightedAt (a b k : ℕ) : ℚ := squareAt a b k / ((k : ℚ)*(k+1))

private theorem period_shift (a b j r : ℕ) :
    squareAt a b (j*(a.lcm b)+r) = squareAt a b r := by
  have same (d : ℕ) (hd : d ∣ a.lcm b) : (j*(a.lcm b)+r)%d = r%d := by
    obtain ⟨z,hz⟩ := hd
    rw [hz, show j*(d*z)+r = (j*z)*d+r by ring, Nat.mul_add_mod_self_right]
  simp only [squareAt, same a (Nat.dvd_lcm_left a b), same b (Nat.dvd_lcm_right a b)]

/-- The period charge is the same when the first address is shifted. -/
theorem phase_sum {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (K : ℕ) :
    ∑ r ∈ range (a.lcm b), squareAt a b (K+r) = (a.lcm b : ℚ)*meanSquare a b := by
  induction K with
  | zero => simpa only [Nat.zero_add] using period_sum ha hb
  | succ K ih =>
    have shift : squareAt a b (K+a.lcm b) = squareAt a b K := by
      simpa only [one_mul, Nat.add_comm K (a.lcm b)] using period_shift a b 1 K
    have slide := (sum_range_succ (fun r ↦ squareAt a b (K+r)) (a.lcm b)).symm.trans
      (sum_range_succ' (fun r ↦ squareAt a b (K+r)) (a.lcm b))
    simp only [Nat.add_zero, shift] at slide
    rw [← ih]
    simpa only [Nat.succ_add, Nat.add_succ] using (add_right_cancel slide).symm

/-- At any positive address K, the infinite reciprocal-weighted tail is within
L*M/(K*(K+1)) of M/K, where L is the least common period and M its exact mean. -/
theorem weighted_tail {a b K : ℕ} (ha : 0 < a) (hb : 0 < b) (hK : 0 < K) :
    Summable (fun i : ℕ ↦ (weightedAt a b (K+i) : ℝ)) ∧
      |(∑' i : ℕ, (weightedAt a b (K+i) : ℝ)) - (meanSquare a b : ℝ)/K| ≤
        (a.lcm b : ℝ)*(meanSquare a b : ℝ)/((K : ℝ)*(K+1)) := by
  have point (k : ℕ) : (weightedAt a b k : ℝ) = (squareAt a b k : ℝ)*PeriodicTail.width k := by
    simp [weightedAt, PeriodicTail.width, div_eq_mul_inv]
  have mass (s : ℕ) : ∑ r ∈ range (a.lcm b), (squareAt a b (s+r) : ℝ) =
      (a.lcm b : ℝ)*(meanSquare a b : ℝ) := by exact_mod_cast phase_sum ha hb s
  have result := PeriodicTail.enclosure (f := fun k ↦ (squareAt a b k : ℝ))
    (Nat.lcm_pos ha hb) hK (fun k ↦ Rat.cast_nonneg.mpr (sq_nonneg _)) mass
  simpa only [point, PeriodicTail.width, mul_one_div] using result

/-- The same upper endpoint covers every finite billing window beginning at K. -/
theorem window_upper {a b K : ℕ} (ha : 0 < a) (hb : 0 < b) (hK : 0 < K) (W : ℕ) :
    ∑ i ∈ range W, weightedAt a b (K+i) ≤
      meanSquare a b/K + (a.lcm b : ℚ)*meanSquare a b/((K : ℚ)*(K+1)) := by
  obtain ⟨hs, enclosure⟩ := weighted_tail ha hb hK
  have partialSum := hs.sum_le_tsum (range W) (fun i _ ↦
    Rat.cast_nonneg.mpr (show 0 ≤ weightedAt a b (K+i) by unfold weightedAt squareAt; positivity))
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact partialSum.trans (by linarith only [(abs_le.mp enclosure).2])

/-- For neighbouring labels the mean price is one sixth of the period plus one sixth. -/
theorem adjacent_mean (q : ℕ) : meanSquare q (q+1) = ((q : ℚ)*(q+1)+1)/6 := by
  simp only [meanSquare, Nat.gcd_self_add_right, Nat.gcd_one_right, Nat.cast_one, Nat.cast_add]
  ring

end CleanPeaches.ResiduePairMoment
