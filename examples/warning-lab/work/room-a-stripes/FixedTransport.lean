import FixedDominance
import SlideSeed

noncomputable section
namespace Stripes.Fixed
open Center Polynomial Finset SquareTest

variable {i j n σ k B U z b : ℕ} {d r h : ℤ} {x y : ℚ} {p P : ℚ[X]}

theorem clear_eval (price : Exact y d) (point : Exact x h) (low : 0 ≤ r)
    (cap : d ≤ r) (room : ((n:ℤ)+1)*r < h) (cost : Costs p 0 0) :
    High (x/(x-y)*p.eval x-(cut n (pole n y p)).eval x) (n*h) := by
  have margin := mul_nonneg (Int.natCast_nonneg n) low
  rw [add_mul,one_mul] at room
  have below : d < h := by omega
  have diff : x ≠ y := by
    rintro rfl
    have := point.unique price
    omega
  have first := point.div price
  have den : Exact (x/y-1) 0 := by
    rw [sub_eq_add_neg,add_comm]
    exact (exact_neg one_cost).add (first.high.of_le (by omega))
  have value := cost.at_value (point.high.of_le (by omega))
  have initial : High (x/(x-y)*p.eval x-(pole n y p).eval x) (n*h) := by
    rw [pole_eval price.ne diff]
    apply (((power_high first.high (n+1)).mul value).div den).of_le
    have := mul_le_mul_of_nonneg_left cap (Int.natCast_nonneg n)
    push_cast
    linarith
  have tail := tail_price (pole_cost (cost.relax le_rfl low) price cap n) point.high (by omega) n
  have last := tail.of_le (by linarith : (n:ℤ)*h ≤ 0+(↑n+1)*(h-r))
  simpa only [sub_add_sub_cancel] using initial.add last

theorem near_price (cost : Costs P 0 0) (point : Exact x h) (low : 0 ≤ r)
    (cap : d ≤ r) (room : ((n:ℤ)+1)*r < h)
    (price : Exact y d) (near : High (P.eval x-k) (n*h)) :
    High (x/(x-y)*w k j-(cut n (pole n y (weightPoly P j))).eval x) (n*h) := by
  have margin := mul_nonneg (Int.natCast_nonneg n) low
  have below : d < h := by rw [add_mul,one_mul] at room;omega
  have start : Exact (x-y) d := by
    rw [sub_eq_add_neg,add_comm]
    exact (exact_neg price).add (point.high.of_le (by omega))
  have free := (point.div start).high.of_le (by omega : (0:ℤ) ≤ h-d)
  have live := cost.at_value (point.high.of_le (by rw [add_mul,one_mul] at room;omega))
  have change := free.mul (ordinary_near live near j)
  have base := clear_eval price point low cap room (poly_int cost j)
  rw [zero_add] at change
  convert base.sub change using 1
  ring

def contribution (z i j : ℕ) (k : ℕ) :=
  (z:ℚ)*((w k j:ℚ)/((↑(i+z:ℕ):ℚ)-j))

theorem sample_value (cost : Costs P 0 0)
    (point : Exact x h) (low : 0 ≤ r) (room : ((n:ℤ)+1)*r < h)
    (near : High (P.eval x-k) (n*h)) (form : (z:ℚ)=x*2^σ)
    (size : (↑(Nat.log 2 (max i j)):ℤ) ≤ r) :
    High (contribution z i j k-(cut n (term P i σ n j)).eval x) (n*h) := by
  have first := mul_nonneg (Int.natCast_nonneg n) low
  have pos : 0 ≤ h := by rw [add_mul,one_mul] at room;omega
  rw [term,contribution]
  split
  · rename_i eq
    subst j
    have zero : (z:ℚ) ≠ 0 := by rw [form];exact mul_ne_zero point.ne (by positivity)
    rw [Nat.cast_add,add_sub_cancel_left,mul_div_cancel₀ _ zero]
    have tail := tail_price (poly_int cost i) point.high pos n
    have base := tail.of_le (by linarith : (n:ℤ)*h ≤ 0+(↑n+1)*(h-0))
    have change := ordinary_near (cost.at_value (point.high.of_le pos)) near i
    convert base.sub change using 1
    ring
  rename_i apart
  obtain ⟨d,le,hit⟩ := natural_difference apart
  rw [max_comm j i] at le
  have price : Exact (offset i σ j) ((d:ℤ)-σ) := hit.div (exact_two σ)
  have base := near_price (j:=j) cost point low (by omega) room price near
  have eq : (z:ℚ)*((w k j:ℚ)/((↑(i+z:ℕ):ℚ)-j)) =
      x/(x-offset i σ j)*w k j := by
    rw [Nat.cast_add,form,offset,sub_div' (by positivity)]
    rw [div_div_eq_mul_div]
    ring
  rwa [eq]

theorem cut_sum (f : ℕ → ℚ[X]) (s : Finset ℕ) (n : ℕ) :
    cut n (∑ j ∈ s,f j)=∑ j ∈ s,cut n (f j) := by
  ext r
  rw [cut_coeff,finsetSum_coeff,finsetSum_coeff]
  simp only [cut_coeff]
  split <;> simp_all

theorem local_read (cost : Costs P 0 0) (point : Exact x h)
    (room : ((n:ℤ)+1)*Nat.log 2 B < h) (near : High (P.eval x-k) (n*h))
    (form : (z:ℚ)=x*2^σ) (le : i ≤ B) (hit : High (Slide.shortMoment k (i+z) B) (n*h)) :
    High ((test P i σ n B).eval x) (n*h) := by
  have total := (nat_high z).mul hit
  rw [zero_add,Slide.shortMoment,mul_sum] at total
  have gap : High (∑ j ∈ range (B+1),
      (contribution z i j k-(cut n (term P i σ n j)).eval x)) (n*h) := by
    apply High.sum
    intro j mem
    exact sample_value cost point (by omega) room near form (by
      have lim := Nat.log_mono_right (b:=2) (max_le le (mem_range_succ_iff.mp mem))
      omega)
  rw [sum_sub_distrib] at gap
  unfold contribution at gap
  rw [test,cut_sum,eval_finsetSum]
  simpa only [sub_sub_cancel] using total.sub gap

end Stripes.Fixed
