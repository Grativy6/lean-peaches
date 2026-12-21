import BalancedFill

/- Sharp number of distinct inputs carrying the last one-hold
   transition. The final time is N+4. Preserve *each* history up to
   age k. There are N+2 units, one forced to its own location.
   Each other location can supply at most 2^(N+3-k) units. -/
noncomputable section
namespace FrozenPrice
open Finset GapWord Hidden Pattern TwoEnds ThinCell Buckets OneHold BalancedFill
variable {N i k : ℕ} {w : Rates} {μ : Tree}

def bill (N k : ℕ) := N / cap k (N+3) + 2

theorem floor (a : TwoEnds.present w (N+3) (capacity (N+3))) (h : Shows μ w)
    (fixed : LockedPasts.fixed k μ w) (low : 2≤k) (high : k≤N+3) :
    bill N k ≤ (supported N μ).card := by
  have l : N+1≤((supported N μ).card-1)*cap k (N+3) :=
    LockedPasts.capacity_bound a h fixed low high
  have v := (Nat.div_lt_iff_lt_mul (pos k (N+3))).mpr l
  unfold bill
  have l₂ := ThinCell.lower h a
  exact (Nat.add_le_add_right (show N/cap k (N+3)+1≤(supported N μ).card-1 from v) 1).trans_eq (Nat.sub_add_cancel (by omega))

theorem guarded (a : TwoEnds.present w (N+3) (capacity (N+3)))
    (k : ℕ) (m : i<N+2) :
    copies N (tree k (N+3) w) (path (N+3) i) = (amount k (N+3) i:ℝ) := by
  have v : i<N+3 := by omega
  have no : Advance.pay k (N+3) (path (N+3) i)=0 := by simp [Advance.pay,OneHold.size v]
  rw [copies,tree,FillTree.tally,no,mul_zero,add_zero,FillTree.follows v le_rfl,
    weight,last,List.length_cons,OneHold.size v,mul_left_comm,PaceMass.final_unit a,mul_one]

theorem who (N k : ℕ) (h : i<N+2) :
    0<amount k (N+3) i ↔ i=N+1 ∨ i≤N/cap k (N+3) := by
  by_cases e : i=N+1
  · simp [amount,e]
  rw [lit (by omega : i+3≤N+3),Nat.le_div_iff_mul_le (pos k (N+3))]
  omega

theorem attained (a : TwoEnds.present w (N+3) (capacity (N+3))) (k : ℕ) :
    (supported N (tree k (N+3) w)).card=bill N k := by
  let f := fun i => 0<copies N (tree k (N+3) w) (path (N+3) i)
  have m : (range (N+2)).filter f = insert (N+1) (range (N/cap k (N+3)+1)) := by
    ext i
    rw [mem_filter,mem_range,mem_insert,mem_range]
    have lim := Nat.div_le_self N (cap k (N+3))
    by_cases l : i<N+2
    · have eq : f i ↔ 0<amount k (N+3) i := by
        unfold f
        rw [guarded a k l]
        exact Nat.cast_pos
      rw [eq,who N k l]
      omega
    omega
  have inj : Set.InjOn (path (N+3)) ↑((range (N+2)).filter f) := by
    intro i x j y t
    have u := mem_range.mp (mem_filter.mp x).1
    have v := mem_range.mp (mem_filter.mp y).1
    exact inject (by omega) (by omega) t
  have ne : N+1∉range (N/cap k (N+3)+1) := by
    rw [mem_range];have := Nat.div_le_self N (cap k (N+3));omega
  rw [supported,← OneHold.all,filter_image,card_image_iff.mpr inj,m,
    card_insert_of_notMem ne,card_range]
  rfl

theorem sharp (a : TwoEnds.present w (N+3) (capacity (N+3))) (low : 2≤k) (high : k≤N+3) :
    (∀ ν, Shows ν w → LockedPasts.fixed k ν w → bill N k ≤ (supported N ν).card) ∧
    ∃ ν, Shows ν w ∧ Hidden.counted ν (N+4) (capacity (N+3)) ∧
      LockedPasts.fixed k ν w ∧ (supported N ν).card=bill N k :=
  ⟨fun _ h g => floor a h g low high,
    _,BalancedFill.clocks a k,BalancedFill.units k (N+3) a.2.1,
    BalancedFill.fixed k (N+3) w,attained a k⟩

theorem ladder : bill 15 14=2 ∧ bill 15 15=3 ∧ bill 15 16=5 ∧ bill 15 17=9 ∧
    bill 15 18=17 := by decide

end FrozenPrice
