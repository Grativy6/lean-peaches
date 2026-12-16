import AllModuli
import Silent

/-! A histogram made from the surviving entries, after a single stretch is lost.
A matching count forces even a missing number to leave a trace in the other list. -/
namespace LostDigits
open Finset Seven BinarySlices.Ticket

def hist (q : ℕ) (s : Finset ℕ) (r : ℕ) := ∑ x ∈ s, if x % q = r then 1 else 0

theorem transfer {q m x : ℕ} {r s : Finset ℕ} (hr : r ⊆ full m) (hs : s ⊆ full m)
    (same : hist q r = hist q s) (absent : x ∈ full m \ r) :
    ∃ y ∈ full m \ s, y ≡ x [MOD q] := by
  let f := fun a : ℕ => if a % q = x % q then 1 else (0:ℕ)
  have eq : ∑ a ∈ r, f a = ∑ a ∈ s, f a := congrFun same _
  have pos : 0 < ∑ a ∈ full m \ r, f a :=
    sum_pos' (fun _ _ => Nat.zero_le _) ⟨x,absent,by simp [f]⟩
  have a := sum_sdiff (f:=f) hr
  have b := sum_sdiff (f:=f) hs
  by_contra! bad
  have none : ∑ a ∈ full m \ s, f a = 0 := by
    exact sum_eq_zero fun y hy => ite_eq_right (bad y hy)
  omega

theorem from_gap {q m x : ℕ} {r s : Finset ℕ} {i j : Model} (hm : 2 ≤ m)
    (hr : r ⊆ row m i) (hs : s ⊆ row m j) (same : hist q r = hist q s)
    (gap : x ∈ holes m i) : ∃ y ∈ full m \ s, y ≡ x [MOD q] :=
  transfer (hr.trans sdiff_subset) (hs.trans sdiff_subset) same
    (mem_sdiff.mpr ⟨Seven.subset hm _ gap,fun h => (mem_sdiff.mp (hr h)).2 gap⟩)

theorem in_stretch {m d a b : ℕ} {s : Finset ℕ} {i : Model}
    (hs : stretch d (row m i) s) (ha : a ∈ full m \ s) (hb : b ∈ full m \ s)
    (xa : a ∉ holes m i) (xb : b ∉ holes m i)
    (x : ℕ) (ax : a ≤ x) (xb' : x ≤ b) : x ∈ full m \ s := by
  have hx : x ∈ full m := mem_range.mpr (xb'.trans_lt (mem_range.mp (mem_sdiff.mp hb).1))
  refine mem_sdiff.mpr ⟨hx,fun h => ?_⟩
  exact hs.2 a b
    (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1,xa⟩,(mem_sdiff.mp ha).2⟩)
    (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hb).1,xb⟩,(mem_sdiff.mp hb).2⟩)
    x (hs.1.1 h) ax xb' h

theorem width {m d a b : ℕ} {s : Finset ℕ} {i : Model} (hm : 2 ≤ m)
    (hs : stretch d (row m i) s) (ha : a ∈ full m \ s) (hb : b ∈ full m \ s)
    (xa : a ∉ holes m i) (xb : b ∉ holes m i) : b ≤ a + d + 1 := by
  have sub : Icc a b ⊆ (row m i \ s) ∪ holes m i := by
    intro x h
    obtain ⟨l,u⟩ := mem_Icc.mp h
    have t := in_stretch hs ha hb xa xb x l u
    by_cases g : x ∈ holes m i
    · exact mem_union_right _ g
    exact mem_union_left _ (mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp t).1,g⟩,(mem_sdiff.mp t).2⟩)
  have w := (card_le_card sub).trans (card_union_le _ _)
  rw [Nat.card_Icc,Seven.size hm] at w
  have := hs.1.2
  omega

theorem two_needed {m d a b : ℕ} {s : Finset ℕ} {i : Model}
    (hs : stretch d (row m i) s) (ha : a ∈ full m \ s) (hb : b ∈ full m \ s)
    (xa : a ∉ holes m i) (xb : b ∉ holes m i) (ne : a ≠ b) : 2 ≤ d := by
  have sub : ({a,b} : Finset ℕ) ⊆ row m i \ s := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1,xa⟩,(mem_sdiff.mp ha).2⟩
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hb).1,xb⟩,(mem_sdiff.mp hb).2⟩
  exact (card_pair ne) ▸ (card_le_card sub).trans hs.1.2

theorem faithful {q m : ℕ} {r s : Finset ℕ} (large : 4*m+1 < q)
    (a : r ⊆ full m) (b : s ⊆ full m) (same : hist q r = hist q s) : r = s := by
  have small (x : ℕ) (h : x ∈ full m) : x < q := by
    have t : x < 4*m+2 := mem_range.mp h
    omega
  ext x
  constructor
  · intro hx
    by_contra z
    obtain ⟨y,hy,h⟩ := transfer b a same.symm (mem_sdiff.mpr ⟨a hx,z⟩)
    have e := h.eq_of_lt_of_lt (small y (mem_sdiff.mp hy).1) (small x (a hx))
    exact (mem_sdiff.mp hy).2 (e.symm ▸ hx)
  intro hx
  by_contra z
  obtain ⟨y,hy,h⟩ := transfer a b same (mem_sdiff.mpr ⟨b hx,z⟩)
  have e := h.eq_of_lt_of_lt (small y (mem_sdiff.mp hy).1) (small x (b hx))
  exact (mem_sdiff.mp hy).2 (e.symm ▸ hx)

theorem exact_list {q m d : ℕ} {i j : Model} {r s : Finset ℕ} (hm : 2 ≤ m)
    (large : 4*m+1 < q) (budget : d < 2*m) (hr : stretch d (row m i) r)
    (hs : stretch d (row m j) s) (same : hist q r = hist q s) : i = j := by
  have eq := faithful large (hr.1.1.trans sdiff_subset) (hs.1.1.trans sdiff_subset) same
  subst s
  rcases lt_trichotomy (left m i) (left m j) with l|l|l
  · have p := (collision hm l).mp ⟨_,hr,hs⟩
    unfold price at p
    unfold left at l p
    split_ifs at * <;> omega
  · exact distinct hm l
  have p := (collision hm l).mp ⟨_,hs,hr⟩
  unfold price at p
  unfold left at l p
  split_ifs at * <;> omega
end LostDigits
