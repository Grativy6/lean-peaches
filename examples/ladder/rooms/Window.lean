import FourLost

/-! A local window for three missing stored entries. The long row
and the 66-place grid have the same possible five-place views modulo 7. -/
namespace SevenCounters
open Finset Seven BinarySlices.Ticket LostDigits

def window (m : ℕ) (i : Model) (a n : ℕ) :=
  (range n).filter fun j =>
    a+j ≤ 4*m+1 ∧ a+j ≠ left m i ∧ a+j ≠ right m i

theorem in_window {m a n j : ℕ} {i : Model} :
    j ∈ window m i a n ↔ j < n ∧ a+j ∈ row m i := by
  simp only [window,mem_filter,mem_range,present]

/-- If a window is near a hole or a boundary, keep its signed
offset there. Otherwise use a clear stretch at 21 through 31. -/
theorem shift {m a : ℕ} (big : 16 ≤ m) (per : m%7 = 2)
    (start : a ≤ 4*m+1) (i : Model) :
    ∃ b ≤ 65, a%7 = b%7 ∧
      ∀ j < 5, (a+j ∈ row m i ↔ b+j ∈ row 16 i) := by
  by_cases endZone : 4*m ≤ a+4
  · refine ⟨a+64-4*m,by omega,by omega,?_⟩
    intro j hj
    fin_cases i <;> norm_num [present,left,right] <;> omega
  by_cases nearL : a ≤ left m i ∧ left m i ≤ a+4
  · refine ⟨a + left 16 i - left m i,?_,?_,?_⟩
    · fin_cases i <;> norm_num [left] at * <;> omega
    · fin_cases i <;> norm_num [left] at * <;> omega
    intro j hj
    fin_cases i <;> norm_num [present,left,right] at * <;> omega
  by_cases nearR : a ≤ right m i ∧ right m i ≤ a+4
  · refine ⟨a + right 16 i - right m i,?_,?_,?_⟩
    · fin_cases i <;> norm_num [right,left] at * <;> omega
    · fin_cases i <;> norm_num [right,left] at * <;> omega
    intro j hj
    fin_cases i <;> norm_num [present,left,right] at * <;> omega
  refine ⟨21+a%7,by omega,by omega,?_⟩
  intro j hj
  fin_cases i <;> norm_num [present,left,right] at * <;> omega

theorem same_window {m a n : ℕ} (big : 16 ≤ m) (per : m%7 = 2)
    (start : a ≤ 4*m+1) (i : Model) (small : n ≤ 5) :
    ∃ b ≤ 65, a%7 = b%7 ∧ window m i a n = window 16 i b n := by
  obtain ⟨b,lo,eq,how⟩ := shift big per start i
  refine ⟨b,lo,eq,?_⟩
  ext j
  rw [in_window,in_window]
  by_cases h : j < n
  · rw [how j (by omega)]
  simp [h]

theorem run {m : ℕ} {i : Model} {s : Finset ℕ}
    (big : 16 ≤ m) (cut : stretch 3 (row m i) s) :
    ∃ a ≤ 4*m+1, ∃ n ≤ 5,
      row m i \ s = (window m i a n).image (a + ·) := by
  let z := row m i \ s
  by_cases has : z.Nonempty
  · let a := z.min' has
    let b := z.max' has
    have ha : a ∈ z := min'_mem ..
    have hb : b ∈ z := max'_mem ..
    obtain ⟨ga,nsa⟩ := mem_sdiff.mp ha
    obtain ⟨gb,nsb⟩ := mem_sdiff.mp hb
    have aw := mem_sdiff.mp ga
    have bw := mem_sdiff.mp gb
    have bound : b ≤ a + 3 + 1 := width (by omega : 2 ≤ m) cut
      (mem_sdiff.mpr ⟨aw.1,nsa⟩) (mem_sdiff.mpr ⟨bw.1,nsb⟩) aw.2 bw.2
    refine ⟨a,(present.mp ga).1,b-a+1,by omega,?_⟩
    ext x
    constructor
    · intro hx
      have l : a ≤ x := min'_le _ x hx
      have u : x ≤ b := le_max' _ x hx
      apply mem_image.mpr
      refine ⟨x-a,in_window.mpr ⟨by omega,?_⟩,by omega⟩
      rw [Nat.add_sub_of_le l]
      exact (mem_sdiff.mp hx).1
    intro hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨low,yes⟩ := in_window.mp hj
    have ab : a ≤ b := min'_le _ b hb
    exact mem_sdiff.mpr ⟨yes,cut.2 a b ha hb _ yes (by omega) (by omega)⟩
  have out := not_nonempty_iff_eq_empty.mp has
  exact ⟨0,by omega,0,by omega,by rw [show row m i \ s = ∅ from out]; simp [window]⟩

end SevenCounters
