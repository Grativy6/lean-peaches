import clients.WindowBand
import clients.GridChecks

/-! # Bridging the finite range to the uniform window theorem

Each certificate covers a whole interval of cutoffs with 256 bins. The counts
come from a length-900 mask; every squarefree number survives that mask.
The 684 certificates use only natural-number arithmetic. -/

namespace CleanPeaches.TurnGrid
open Finset PrimeTurn MovingPair

private def tag (n : ℕ) : ℕ := if mask n then 1 else 0

private theorem mask_period (t k : ℕ) : mask (t*900+k) = mask k := by
  have h4 : (t*900+k)%4 = k%4 := by rw [show t*900+k=t*225*4+k by ring,Nat.mul_add_mod_self_right]
  have h9 : (t*900+k)%9 = k%9 := by rw [show t*900+k=t*100*9+k by ring,Nat.mul_add_mod_self_right]
  have h25 : (t*900+k)%25 = k%25 := by rw [show t*900+k=t*36*25+k by ring,Nat.mul_add_mod_self_right]
  simp only [mask,h4,h9,h25]

private theorem count_step (n : ℕ) : count (n+1) = count n + tag (n+1) := by
  have residual : n%900 < 900 := Nat.mod_lt _ (by decide)
  have h : countPiece (n%900+1) = countPiece (n%900)+tag (n%900+1) :=
    checked_prefix ⟨n%900,residual⟩
  have shift : tag (n+1) = tag (n%900+1) := by
    have e : n+1=n/900*900+(n%900+1) := by have := Nat.div_add_mod n 900; omega
    rw [e,tag,mask_period]
    rfl
  unfold count
  rw [shift]
  by_cases edge : n%900=899
  · rw [show (n+1)/900=n/900+1 by omega, show (n+1)%900=0 by omega, edge]
    rw [edge] at h
    have e1 : countPiece (899+1)=576 := by decide
    have e0 : countPiece 0=0 := by decide
    omega
  · rw [show (n+1)/900=n/900 by omega, show (n+1)%900=n%900+1 by omega,h]
    omega

private theorem prefix_tag (n : ℕ) : ∑ i ∈ range n, tag (i+1) = count n := by
  induction n with
  | zero => decide
  | succ n ih => rw [sum_range_succ,ih,count_step]

private theorem interval_tag {l u : ℕ} (le : l ≤ u) :
    ∑ r ∈ range (u-l), tag (l+r+1) = count u-count l := by
  have h := sum_range_add (fun i ↦ tag (i+1)) l (u-l)
  rw [Nat.add_sub_of_le le, prefix_tag, prefix_tag] at h
  omega

private theorem survives {d : ℕ} (sf : Squarefree d) : tag d = 1 := by
  have four : d%4 ≠ 0 := fun h ↦ (Nat.squarefree_iff_prime_squarefree.mp sf) 2 Nat.prime_two
    (Nat.dvd_iff_mod_eq_zero.mpr h)
  have nine : d%9 ≠ 0 := fun h ↦ (Nat.squarefree_iff_prime_squarefree.mp sf) 3 (by decide)
    (Nat.dvd_iff_mod_eq_zero.mpr h)
  have quarter : d%25 ≠ 0 := fun h ↦ (Nat.squarefree_iff_prime_squarefree.mp sf) 5 (by decide)
    (Nat.dvd_iff_mod_eq_zero.mpr h)
  simp [tag,mask,four,nine,quarter]

/-- Upper price in units of 1/1024 on this single bin. The two rounded divisions
are directed outwards, including at an integer quotient boundary. -/
private theorem point {t H u i d : ℕ} (tH : t ≤ H) (Hu : H ≤ u)
    (dl : left u i < d) (dh : d ≤ left u (i+1)) :
    weight H d * 1024 ≤ (tag d : ℚ) * height t u i := by
  let l := left u i
  let h := left u (i+1)
  let C := (1024*u+l)/(l+1)
  let J := t/h
  have pos : 0 < d := by omega
  have pd : 0 < (d : ℚ) := Nat.cast_pos.mpr pos
  have flo : J ≤ H/d := (Nat.le_div_iff_mul_le pos).2
    ((Nat.mul_le_mul_left J dh).trans ((Nat.div_mul_le_self t h).trans tH))
  have ceilBound : 1024*u ≤ C*(l+1) := by
    have div := Nat.div_add_mod (1024*u+l) (l+1)
    have rem : (1024*u+l)%(l+1) < l+1 := Nat.mod_lt _ (Nat.succ_pos l)
    change (l+1)*C+(1024*u+l)%(l+1) = 1024*u+l at div
    rw [Nat.mul_comm (l+1) C] at div
    omega
  have hiBound : 1024*H ≤ C*d := (Nat.mul_le_mul_left 1024 Hu).trans
    (ceilBound.trans (Nat.mul_le_mul_left C dl))
  have parts : ((H%d : ℕ) : ℚ)+(d : ℚ)*((H/d : ℕ) : ℚ)=H := by exact_mod_cast Nat.mod_add_div H d
  have qJ : (J : ℚ) ≤ ((H/d : ℕ) : ℚ) := by exact_mod_cast flo
  have qhi : (1024:ℚ)*H ≤ (C : ℚ)*d := by exact_mod_cast hiBound
  have tail : (1024 : ℚ)*((H%d : ℕ) : ℚ)/d ≤ (C : ℚ) - 1024*J := by
    apply (div_le_iff₀ pd).2
    nlinarith only [qhi,parts, mul_le_mul_of_nonneg_left qJ pd.le]
  have diffPos : 1024*J ≤ C := by
    exact_mod_cast (show (1024:ℚ)*J ≤ C by linarith only [tail,
      (by positivity : 0 ≤ (1024:ℚ)*((H%d : ℕ) : ℚ)/d)])
  by_cases sf : Squarefree d
  · rw [survives sf, Nat.cast_one,one_mul]
    simp only [weight,ite_eq_left sf,one_mul,height]
    change (1+((H%d : ℕ):ℚ)/d)*1024 ≤ ((1024+min 1024 (C-1024*J) : ℕ) : ℚ)
    have basic : ((H%d : ℕ):ℚ)/d ≤ 1 := (div_le_one pd).2 (by exact_mod_cast (Nat.mod_lt H pos).le)
    rw [Nat.cast_add,Nat.cast_min,Nat.cast_sub diffPos,Nat.cast_mul]
    push_cast
    have cheap : (1024:ℚ)*((H%d : ℕ):ℚ)/d ≤ 1024 := by
      simpa only [mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left basic (by decide : (0:ℚ) ≤ 1024)
    have cap := le_min cheap tail
    rw [show (1+((H%d : ℕ):ℚ)/d)*1024 = 1024+1024*((H%d : ℕ):ℚ)/d by ring]
    exact add_le_add_right cap _
  · simp only [weight,ite_eq_right sf,zero_mul]
    positivity

private theorem band_sound {t H u : ℕ} (tH : t ≤ H) (Hu : H ≤ u)
    (paid : tally t u 256 ≤ 1024*t) : ∑ d ∈ Icc 1 H, weight H d ≤ (H : ℚ) := by
  let f (k : ℕ) := weight H (k+1)*1024
  have bounded (i : ℕ) : ∑ k ∈ range (left u i), f k ≤ (tally t u i : ℚ) := by
    induction i with
    | zero => simp [left,tally]
    | succ i ih =>
      let l := left u i
      let h := left u (i+1)
      have le : l ≤ h := Nat.div_le_div_right (Nat.mul_le_mul_right u (Nat.le_succ i))
      have localBound : ∑ r ∈ range (h-l), f (l+r) ≤ (binUnits t u i : ℚ) := calc
        _ ≤ ∑ r ∈ range (h-l), (tag (l+r+1) : ℚ)*height t u i := by
          apply sum_le_sum
          intro r hr
          have index := mem_range.mp hr
          exact point tH Hu (by omega : l < l+r+1) (by omega : l+r+1 ≤ h)
        _ = _ := by
          rw [←sum_mul]
          have eq : ∑ r ∈ range (h-l), (tag (l+r+1) : ℚ) = ((count h-count l : ℕ) : ℚ) := by
            exact_mod_cast interval_tag le
          rw [eq]
          simp [binUnits,h,l]
      change ∑ k ∈ range h, f k ≤ ((tally t u i + binUnits t u i : ℕ) : ℚ)
      rw [show h=l+(h-l) by omega, sum_range_add, Nat.cast_add]
      exact add_le_add ih localBound
  have lifted : (∑ k ∈ range H, f k) ≤ (tally t u 256 : ℚ) := calc
    _ ≤ ∑ k ∈ range u, f k := sum_le_sum_of_subset_of_nonneg (range_mono Hu)
      (fun k _ _ ↦ by dsimp [f,weight]; split <;> positivity)
    _ ≤ _ := by simpa only [left,Nat.mul_div_cancel_left _ (by decide : 0 < 256)] using bounded 256
  have toRange (n : ℕ) : ∑ d ∈ Icc 1 n, weight H d = ∑ i ∈ range n, weight H (i+1) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_Icc_succ_top (Nat.succ_pos n),sum_range_succ,ih]
  have units : (tally t u 256 : ℚ) ≤ 1024*(H : ℚ) := by
    exact_mod_cast (paid.trans (Nat.mul_le_mul_left 1024 tH))
  rw [toRange]
  dsimp only [f] at lifted
  rw [← sum_mul] at lifted
  linarith only [lifted,units]

private theorem apply_schedule {fuel t H : ℕ} (lo : t ≤ H) (hi : H < 3944196)
    (ok : pass fuel t = true) : ∑ d ∈ Icc 1 H, weight H d ≤ (H : ℚ) := by
  induction fuel generalizing t with
  | zero => simp only [pass,decide_eq_true_eq] at ok; omega
  | succ fuel ih =>
    have below : ¬3944196 ≤ t := by omega
    simp only [pass,ite_eq_right below,Bool.and_eq_true,decide_eq_true_eq] at ok
    by_cases here : H ≤ last t
    · exact band_sound lo here ok.1
    · exact ih (by omega : last t+1 ≤ H) ok.2

theorem weight_budget_from_64 {H : ℕ} (lo : 64 ≤ H) :
    ∑ d ∈ Icc 1 H, weight H d ≤ (H : ℚ) := by
  by_cases large : 3944196 ≤ H
  · exact weight_budget large
  · exact apply_schedule lo (by omega) checked_bands

theorem actual_band_from_64 {H : ℕ} (lo : 64 ≤ H) :
    2*(H+4) ≤ (base H).window H ∧ (base H).window H < (H+3)*(H+4) :=
  ⟨window_late (by omega), window_short (by omega) (weight_budget_from_64 lo)⟩

end CleanPeaches.TurnGrid
