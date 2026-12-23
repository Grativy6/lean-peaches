import OddLocation

noncomputable section
namespace Stripes.View
open Density Finset
open scoped Classical

variable {k l d a D h : ℕ}

/-- Count high indices, including those disks that have no sample.
    A degree-one disk outside the sample range can still change a view. -/
def high (k d : ℕ) := (range (2^d)).filter (fun a => 2 ≤ symbol k a d)

theorem high_paid (k d : ℕ) :
    (high k d).card+1 ≤ (weakSet k d).card := by
  have step (a : ℕ) (lo : a < 2^d) :
      samples k a d + (if 2 ≤ symbol k a d then 1 else 0) ≤
      size k a d + (if weak k a d then 1 else 0) := by
    have eq := symbol_eq (k:=k) lo
    have weak_iff := symbol_zero (k:=k) lo
    rw [← weak_iff]
    split_ifs <;> omega
  have total := sum_le_sum (s:=range (2^d)) (fun i h => step i (mem_range.mp h))
  rw [sum_add_distrib,sum_add_distrib,sample_total] at total
  rw [high,weakSet,card_filter,card_filter]
  have := degree_total k d
  omega

/-- Retain the initial addresses, plus all high indices at the chosen
    depth. Membership depends only on indices at that depth. -/
def keep (k D h : ℕ) :=
  (range (2^h)).filter (fun a => a ≤ tri h+(D-h) ∨ 2 ≤ symbol k a h)

def cost (D h : ℕ) := D-h+2*tri h

theorem keep_small (k D h : ℕ) : (keep k D h).card ≤ cost D h+1 := by
  have sub : keep k D h ⊆ range (tri h+(D-h)+1) ∪ high k h := by
    intro x hx
    obtain ⟨mem,low|big⟩ := mem_filter.mp hx
    · exact mem_union_left _ (mem_range_succ_iff.mpr low)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem,big⟩)
  have bound := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at bound
  have := high_paid k h
  have := weak_bound k h
  unfold cost
  omega

theorem keep_zero (lo : a < 2^d) (large : 4 ≤ h) (fit : tri D < 2^h)
    (le : d ≤ D) (zero : symbol k a d=0) : a ∈ keep k D h := by
  have z := (symbol_zero lo).mp zero
  have cap := (tri_mono le).trans_lt fit
  have short := (weak_low lo z).trans_lt cap
  refine mem_filter.mpr ⟨mem_range.mpr short,?_⟩
  rcases confined lo cap large z with x|x
  · exact Or.inl (by omega)
  · exact Or.inr ((Flow.paid_level_cap short z.1) ▸ x.2)

theorem high_small (k : ℕ) (large : 4 ≤ h) (fit : tri D < 2^h) (le : d ≤ D) :
    (high k d).card ≤ cost D h := by
  have sub : weakSet k d ⊆ keep k D h := by
    intro x hx
    obtain ⟨mem,z⟩ := mem_filter.mp hx
    have lo := mem_range.mp mem
    exact keep_zero lo large fit le ((symbol_zero lo).mpr z)
  exact Nat.le_of_succ_le_succ ((high_paid _ _).trans
    ((card_le_card sub).trans (keep_small _ _ _)))

def Active (k D h a d : ℕ) : Prop :=
  d < h ∨ a ∈ keep k D h ∨ 2 ≤ symbol k a d

def layer (k D h d : ℕ) := (range (2^d)).filter (fun a => Active k D h a d)

theorem width (k : ℕ) (large : 4 ≤ h) (fit : tri D < 2^h)
    (late : h ≤ d) (le : d ≤ D) :
    (layer k D h d).card ≤ 2*cost D h+1 := by
  have sub : layer k D h d ⊆ keep k D h ∪ high k d := by
    intro x hx
    obtain ⟨mem,early|flag|big⟩ := mem_filter.mp hx
    · omega
    · exact mem_union_left _ flag
    · exact mem_union_right _ (mem_filter.mpr ⟨mem,big⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  have := high_small k large fit le
  have := keep_small k D h
  omega

/-- If we skip a node, both its children stay outside the computation
    until depth D. All three indices must be one. -/
theorem default_one (lo : a < 2^d) (large : 4 ≤ h) (fit : tri D < 2^h)
    (le : d ≤ D) (skip : ¬Active k D h a d) : symbol k a d=1 := by
  unfold Active at skip
  have nz : symbol k a d ≠ 0 := fun z => skip (Or.inr (Or.inl (keep_zero lo large fit le z)))
  omega

theorem silent (lo : a < 2^d) (large : 4 ≤ h) (fit : tri D < 2^h)
    (lt : d < D) (skip : ¬Active k D h a d) :
    symbol k a (d+1)=1 ∧ symbol k (a+2^d) (d+1)=1 ∧
    ¬Active k D h a (d+1) ∧ ¬Active k D h (a+2^d) (d+1) := by
  have p := default_one lo large fit lt.le skip
  have miss : a ∉ keep k D h := fun h => skip (Or.inr (Or.inl h))
  have late : h ≤ d := by unfold Active at skip;omega
  have far : a+2^d ∉ keep k D h := by
    intro mem
    have := mem_range.mp (mem_filter.mp mem).1
    have := Nat.pow_le_pow_right (by decide : 0 < 2) late
    omega
  have l : symbol k a (d+1) ≠ 0 :=
    fun z => miss (keep_zero (by rw [pow_succ];omega) large fit lt z)
  have r := Frequency.positive_right lo (large.trans late) k
  have total := Flow.balance k lo
  have left : symbol k a (d+1)=1 := by omega
  have right : symbol k (a+2^d) (d+1)=1 := by omega
  refine ⟨left,right,?_,?_⟩
  · rintro (early|mem|big)
    · omega
    · exact miss mem
    · omega
  · rintro (early|mem|big)
    · omega
    · exact far mem
    · omega

end Stripes.View
