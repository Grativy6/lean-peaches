import RepeatRate

namespace Orchard
open Finset Filter Stripes.Slide

abbrev Reading := ℕ → ℕ
def preserves (f : Reading) (B u : ℕ) := ∀ b≤B, f (b+u)=f b
def value (s : Finset ℕ) := ∑ i∈s, 2^i
def accepts (f : Reading) (B m w : ℕ) (bad : Finset ℕ) :=
  ∀ t<2^w, t∉bad → preserves f B (2^m*t)
def cover (f : Reading) :=
  ∃ (cost fromIndex : ℕ → ℕ) (bad : ℕ → ℕ → Finset ℕ),
    ∀ B m, fromIndex B ≤ m →
      (bad B m).card≤cost B ∧ accepts f B m (m/3) (bad B m)
def good (f : Reading) (B m : ℕ) (keys : Finset ℕ) :=
  ∀ s⊆keys, preserves f B (2^m*value s)
def block (f : Reading) (B m w : ℕ) := ∀ t<2^w, preserves f B (2^m*t)

variable {f : Reading} {s fail : Finset ℕ} {m w B k t L i C : ℕ}

theorem source : cover deficit := by
  have h (B : ℕ) := eventually_atTop.mp (multiplier_law (range (B+1)))
  choose start ok using h
  refine ⟨fun b => cost (range (b+1)),start,fun b => changes (range (b+1)),?_⟩
  intro b a high
  refine ⟨ok b _ high,?_⟩
  intro u low free x hx
  by_cases e : u=0
  · simp [e]
  exact (copied (by omega : 1≤u) low.le).mp free x (mem_range.mpr (by omega))

theorem range_value (w : ℕ) : value (range w)+1=2^w := by
  unfold value
  induction w with
  | zero => simp
  | succ w ih => rw [sum_range_succ,pow_succ];omega

theorem short (h : ∀ i∈s, i<w) : value s<2^w := by
  have p := sum_le_sum_of_subset (f:=fun i => (2:ℕ)^i)
    (show s⊆range w from fun i hi => mem_range.mpr (h i hi))
  change value s≤value (range w) at p
  have := range_value w
  omega

theorem leading (p : s.Nonempty) : (value s).log2∈s := by
  have m := s.max'_mem p
  have low : 2^(s.max' p)≤value s := by
    have := sum_erase_add s (fun i => (2:ℕ)^i) m
    unfold value
    omega
  have nonzero : value s≠0 := by have := Nat.two_pow_pos (s.max' p);omega
  have high := (Nat.log2_lt nonzero).mpr
    (short (s:=s) (w:=s.max' p+1) fun i hi => Nat.lt_succ_of_le (le_max' s i hi))
  rw [show (value s).log2=s.max' p by have := (Nat.le_log2 nonzero).mpr low;omega]
  exact m

theorem simultaneous (cal : accepts f B m w fail) :
    ∃ keys : Finset ℕ, keys⊆range w ∧ w≤keys.card+fail.card ∧ good f B m keys := by
  let marks := fail.image Nat.log2
  refine ⟨range w \ marks,sdiff_subset,?_,?_⟩
  · have q := card_sdiff_add_card_inter (range w) marks
    have v := (card_le_card (inter_subset_right (s₁:=range w) (s₂:=marks))).trans card_image_le
    rw [card_range] at q
    omega
  · intro s live
    rcases eq_empty_or_nonempty s with rfl|pos
    · intro b _
      simp [value]
    apply cal
    · exact short fun i h => mem_range.mp (mem_sdiff.mp (live h)).1
    · intro lost
      exact (mem_sdiff.mp (live (leading pos))).2 (mem_image.mpr ⟨_,lost,rfl⟩)

theorem optimal (low : C≤w) :
    ∃ fail : Finset ℕ, fail.card=C ∧ (∀ i∈fail, i<2^w) ∧
      ∀ keys : Finset ℕ, keys⊆range w →
        (∀ s⊆keys, value s∉fail) → keys.card+C≤w := by
  refine ⟨(range C).image (fun i => 2^i),?_,?_,?_⟩
  · rw [card_image_of_injective]
    · exact card_range _
    · intro i j e
      exact Nat.pow_right_injective (by decide : 1<2) e
  · intro n h
    obtain ⟨i,mi,rfl⟩ := mem_image.mp h
    exact Nat.pow_lt_pow_right (by decide) ((mem_range.mp mi).trans_le low)
  · intro keys inside ok
    have h : keys⊆Ico C w := by
      intro x m
      refine mem_Ico.mpr ⟨le_of_not_gt ?_,mem_range.mp (inside m)⟩
      intro lt
      apply ok {x} (singleton_subset_iff.mpr m)
      exact mem_image.mpr ⟨x,mem_range.mpr lt,by simp [value]⟩
    have q := card_le_card h
    rw [Nat.card_Ico] at q
    omega

theorem stretch (cal : accepts f B m w fail)
    (budget : (fail.card+1)*L≤w) :
    ∃ a, m≤a ∧ a+L≤m+w ∧ block f B a L := by
  have fewer : (fail.image fun t => t.log2/L).card < (range (fail.card+1)).card :=
    card_image_le.trans_lt (by rw [card_range];omega)
  obtain ⟨j,mem,miss⟩ := exists_mem_notMem_of_card_lt_card fewer
  have fit := (Nat.mul_le_mul_right L (mem_range.mp mem)).trans budget
  rw [Nat.succ_mul] at fit
  refine ⟨m+j*L,by omega,by omega,?_⟩
  intro t size
  by_cases e : t=0
  · intro x _
    simp [e]
  rw [pow_add,mul_assoc]
  have nz := Nat.mul_ne_zero (Nat.two_pow_pos (j*L)).ne' e
  have hi : 2^(j*L)*t<2^(j*L+L) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left size (Nat.two_pow_pos _)
  apply cal _ (hi.trans_le (Nat.pow_le_pow_right (by decide) fit))
  intro bad
  apply miss
  refine mem_image.mpr ⟨_,bad,?_⟩
  have low := (Nat.le_log2 nz).mpr (Nat.le_mul_of_pos_right (2^(j*L)) (by omega : 0<t))
  have high := (Nat.log2_lt nz).mpr hi
  exact Nat.div_eq_of_lt_le low (by rwa [Nat.succ_mul])

end Orchard
