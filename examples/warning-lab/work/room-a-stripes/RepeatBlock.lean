import SlideRange

noncomputable section
namespace Stripes.Slide
open Finset Filter
open scoped Classical

variable {s : Finset ℕ} {m t j M : ℕ}

def cost (s : Finset ℕ) := ∑ b ∈ s, (3*b-1)*b

def changes (s : Finset ℕ) (m : ℕ) := s.biUnion (fun b => failures b m (m/3))

def Repeats (s : Finset ℕ) (x : ℕ) := ∀ b ∈ s, deficit (b+x)=deficit b

theorem multiplier_law (s : Finset ℕ) :
    ∀ᶠ m : ℕ in atTop, (changes s m).card ≤ cost s := by
  have h : ∀ᶠ m : ℕ in atTop, ∀ b ∈ s, (failures b m (m/3)).card ≤ (3*b-1)*b :=
    (eventually_all_finset s).mpr fun b _ => sparse b
  filter_upwards [h] with m good
  exact card_biUnion_le.trans (sum_le_sum good)

theorem copied (lo : 1 ≤ t) (hi : t ≤ 2^(m/3)) :
    t ∉ changes s m ↔ Repeats s (2^m*t) := by
  constructor
  · intro miss b hb
    by_contra fail
    exact miss (mem_biUnion.mpr ⟨b,hb,show t ∈ failures b m (m/3) from
      mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,hi⟩,fail⟩⟩)
  · intro ok bad
    obtain ⟨b,hb,changed⟩ := mem_biUnion.mp bad
    exact (mem_filter.mp (show t ∈ failures b m (m/3) from changed)).2 (ok b hb)

def bad (s : Finset ℕ) (m j : ℕ) :=
  (Ico m (m+j)).filter (fun r => ¬Repeats s (2^r))

theorem block_cost (bound : (changes s m).card ≤ cost s) (room : j ≤ m/3+1) :
    (bad s m j).card ≤ cost s := by
  apply le_trans _ bound
  apply card_le_card_of_injOn (fun r => 2^(r-m))
  · intro r hr
    obtain ⟨inRange,failed⟩ := mem_filter.mp hr
    obtain ⟨lo,hi⟩ := mem_Ico.mp inRange
    by_contra miss
    have ok := (copied (Nat.two_pow_pos (r-m))
      (Nat.pow_le_pow_right (by decide) (by omega : r-m ≤ m/3))).mp
        (show 2^(r-m) ∉ changes s m from miss)
    rw [← pow_add,Nat.add_sub_of_le lo] at ok
    contradiction
  · intro x hx y hy same
    have left := (mem_Ico.mp (mem_filter.mp hx).1).1
    have right := (mem_Ico.mp (mem_filter.mp hy).1).1
    have := Nat.pow_right_injective (a:=2) le_rfl same
    omega

/-- All sufficiently late windows of cost+1 consecutive exponent
    positions contain a simultaneous copy. -/
theorem bounded_wait (s : Finset ℕ) :
    ∀ᶠ m : ℕ in atTop, ∃ r, m ≤ r ∧ r ≤ m+cost s ∧ Repeats s (2^r) := by
  filter_upwards [multiplier_law s,eventually_ge_atTop (3*cost s)] with m h lo
  have misses := block_cost (j:=cost s+1) h (by omega)
  have less : (bad s m (cost s+1)).card < (Ico m (m+(cost s+1))).card := by
    rw [Nat.card_Ico];omega
  obtain ⟨r,mem,ok⟩ := exists_mem_notMem_of_card_lt_card less
  obtain ⟨a,b⟩ := mem_Ico.mp mem
  exact ⟨r,a,by omega,by by_contra fail;exact ok (mem_filter.mpr ⟨mem,fail⟩)⟩

theorem late_copy (s : Finset ℕ) (start : ℕ) :
    ∃ r, start < r ∧ Repeats s (2^r) := by
  obtain ⟨m,rule⟩ := eventually_atTop.mp (bounded_wait s)
  obtain ⟨r,lo,_,same⟩ := rule (m+start+1) (by omega)
  exact ⟨r,by omega,same⟩

/-- Adding high digits to zero, with the stated width restriction,
    eventually always gives a full row. -/
theorem full_multiples :
    ∀ᶠ m : ℕ in atTop, ∀ t, 1 ≤ t → t ≤ 2^(m/3) →
      (Window.Roots.places (2^m*t)).card=2^m*t := by
  filter_upwards [sparse 0] with m h t pos lo
  have zero : failures 0 m (m/3)=∅ := card_eq_zero.mp (by omega)
  have eq : deficit (row 0 m t)=deficit 0 := by
    by_contra miss
    have bad : t ∈ failures 0 m (m/3) := mem_filter.mpr ⟨mem_Icc.mpr ⟨pos,lo⟩,miss⟩
    rw [zero] at bad
    contradiction
  simp only [deficit,row,zero_add,Nat.zero_sub] at eq
  exact le_antisymm (Density.root_cap _) (Nat.sub_eq_zero_iff_le.mp eq)

end Stripes.Slide
