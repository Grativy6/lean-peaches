import SixWindows
import LateAt138

noncomputable section
namespace Stripes.Lifted
open Center Density Frequency Finset Run Seeds Reentry Moments Window.Settling

variable {A a n b x y k l z e m q i j r u t C D W : ℕ} {β : ℤ}

open Stripes.Continue Deep

theorem straight (base : a=138 ∨ a=394 ∨ a=650) : Prefix a a 40 :=
  ⟨by decide,base,by simp [headAt]⟩

/-- A surviving index three on the right of 138 needs a three
    at its parent because 138 cannot be a seed this early. -/
theorem right_parent (old : 8 ≤ q) (low : q ≤ 9) (hi : 3 ≤ symbol k (138+2^q) (q+1)) :
    Transfer k 10 4 3 7 ∧ symbol k (138+2^q) (q+1) ≤ 3 := by
  have lt : 138 < 2^q :=
    (by decide : 138 < 2^8).trans_le (Nat.pow_le_pow_right (by decide) old)
  have before := stay_left (by decide : 4 ≤ 8) (by decide : 138 < 2^8) old k
  have top := first_cap k
  have no : ¬Seed k 138 q := mt (seeds138 k q).mp (by omega)
  have high : 3 ≤ symbol k 138 q := by
    by_contra! small
    have := (last_two le_rfl lt (by omega) (by omega) no).2.1
    omega
  have root : Transfer k 10 4 3 7 := (from_ten (m:=1) (by decide)
    (by change 3 ≤ symbol k 138 8;omega)).root
  have left : 0 < symbol k 138 (q+1) := by
    have lo : 138 < 2^(q+1) := by rw [pow_succ];omega
    by_contra! bad
    have := weak_low lo ((symbol_zero lo).mp (Nat.eq_zero_of_le_zero bad))
    have := tri_mono (by omega : q+1 ≤ 10)
    have : tri 10=55 := by decide
    omega
  have := Flow.balance k lt
  exact ⟨root,by omega⟩

theorem still_live (base : a=394 ∨ a=650) (hi : 3 ≤ symbol k a 14) :
    ∃ y, a=addr 10 7 y ∧ Live k 10 4 3 7 7 y := by
  rcases base with rfl|rfl
  · have below := stay_left (by decide : 4 ≤ 9) (by decide : 394 < 2^9)
      (by decide : 9 ≤ 14) k
    obtain ⟨root,cap⟩ := right_parent le_rfl (by decide) (hi.trans below)
    exact ⟨3,rfl,root,by decide,by decide,le_antisymm (below.trans cap) hi⟩
  have below := stay_left (by decide : 4 ≤ 10) (by decide : 650 < 2^10)
    (by decide : 10 ≤ 14) k
  obtain ⟨root,cap⟩ := right_parent (by decide) (le_refl 9) (hi.trans below)
  exact ⟨5,rfl,root,by decide,by decide,le_antisymm (below.trans cap) hi⟩

theorem later_read (base : a=394 ∨ a=650) (s : Live k 10 4 3 7 7 y)
    (eq : a=addr 10 7 y) :
    High (moment a k 1) 17 := by
  have r : Reach 7 3 7 36 := ⟨by decide,by decide,by decide⟩
  have early : High (∑ j ∈ range 37, (w k j:ℚ)/((a:ℚ)-j)) 17 := by
    have power : Exact ((2:ℚ)^7) 7 := by simpa using pow_cost 7 1
    have val : (2:ℚ)^7*(∑ j ∈ range 37, (w k j:ℚ)/((a:ℚ)-j))=
        Stripes.Continue.read k 10 7 36 y := by
      rw [← add_sum_erase _ _ (by decide : 10 ∈ range 37),eq,addr]
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,add_sub_cancel_left,
        Stripes.Continue.read,regular,Moments.outside,mul_add]
      congr 1
      have := (odd_price s.odd).ne
      field_simp
    have hit := (s.minimum r).1
    unfold Deep.test at hit
    rw [← val,mul_scale power] at hit
    exact hit
  have p := straight (Or.inr base)
  have sub := range_mono (by decide : 27 ≤ 37)
  have extra : High ((∑ j ∈ range 37, (w k j:ℚ)/((a:ℚ)-j))-sampleSum a k 1) 17 := by
    simp only [sampleSum,pow_one,← sum_sdiff_eq_sub sub]
    apply High.sum
    intro i mem
    obtain ⟨top,bot⟩ := mem_sdiff.mp mem
    rw [mem_range] at top bot
    obtain ⟨u,_,ord⟩ := natural_difference (by omega : a ≠ i)
    have := p.late (by omega) ord
    by_cases le : i ≤ k
    · exact ((weight le).div ord).high.of_le (by omega)
    simp [w,Nat.choose_eq_zero_of_lt (by omega : k < i),High]
  have lite := early.sub extra
  rw [sub_sub_cancel] at lite
  simpa using (p.tail k).1.add lite

theorem short_caps (base : a=394 ∨ a=650) (same : k%2^19=start a (k%2)) :
    symbol k a 14 ≤ 2 := by
  have early (A k h : ℕ) (lt : A < 2^11) (lo : 21 < A) (big : 21 ≤ k%2^19)
      (data : observe (k%2^19) 19 A 11 21 h 1) : symbol k A 14 ≤ 2 := by
    have := observed_index lt lo big data (k:=k) rfl
    exact (stay_left (by decide) lt (by decide) k).trans this.le
  have past (A k h : ℕ) (lt : A < 2^10) (lo : 18 < A) (big : 18 ≤ k%2^19)
      (data : observe (k%2^19) 19 A 10 18 h 1) : symbol k A 14 ≤ 2 := by
    have := observed_index lt lo big data (k:=k) rfl
    exact (stay_left (by decide) lt (by decide) k).trans this.le
  rcases base with rfl|rfl <;> rcases (show k%2=0 ∨ k%2=1 by omega) with z|z <;> rw [z] at same
  · exact early 394 k 33 (by decide) (by decide) (by rw [same];decide) (by rw [same];decide +kernel)
  · exact past 394 k 30 (by decide) (by decide) (by rw [same];decide) (by rw [same];decide +kernel)
  · exact early 650 k 33 (by decide) (by decide) (by rw [same];decide) (by rw [same];decide +kernel)
  exact past 650 k 30 (by decide) (by decide) (by rw [same];decide) (by rw [same];decide +kernel)

theorem base_cap (base : a=138 ∨ a=394 ∨ a=650) (late : 14 ≤ q) (k : ℕ) :
    symbol k a q ≤ 2 := by
  rcases base with rfl|rest
  · exact cap138 k late
  apply (stay_left (by decide : 4 ≤ 14) (by omega : a < 2^14) late k).trans
  by_contra! high
  obtain ⟨y,eq,s⟩ := still_live rest high
  have narrow := ((straight (Or.inr rest)).test k).mp (later_read rest s eq)
  exact high.not_ge (short_caps rest narrow)

end Stripes.Lifted
