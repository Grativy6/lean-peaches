import WindowShare

noncomputable section
namespace Stripes.Group3
open Stripes.Left Expansion Finset
open scoped Classical

variable {m t u i j : ℕ}

def before : ℕ → ℕ
  | 0 => 6
  | j+1 => stage (j+1)-1

def width : ℕ → ℕ
  | 0 => 7
  | j+1 => j+10

def segmentAt (j : ℕ) := Ioc (before j) (before j+width j)

theorem segment_room (late : 28 ≤ m) (active : j ≤ levels m) :
    before j + width j ≤ m := by
  cases j with
  | zero => change 6+7 ≤ m;omega
  | succ k => exact (selected late active).2

theorem segment_next (j : ℕ) : before j+width j ≤ before (j+1) := by
  cases j with
  | zero => decide
  | succ k =>
    have first := stage_growth (k+1)
    have bound (r : ℕ) (big : 7 ≤ r) : 4*r+10 ≤ 2^r := by
      induction r,big using Nat.le_induction with
      | base => decide
      | succ a _ ih => rw [pow_succ];omega
    have := bound (stage (k+1)) (by omega)
    rw [before,before,width]
    omega

theorem segments_apart (earlier : i < j) : before i + width i ≤ before j := by
  have mono : Monotone before :=
    monotone_nat_of_le_succ fun n => (Nat.le_add_right _ _).trans (segment_next n)
  exact (segment_next i).trans (mono earlier)

theorem separate_segments (diff : i≠j) : Disjoint (segmentAt i) (segmentAt j) := by
  rw [segmentAt,segmentAt,disjoint_left]
  intro k one two
  rw [mem_Ioc] at one two
  rcases lt_or_gt_of_ne diff with lt|gt
  · have := segments_apart lt;omega
  have := segments_apart gt;omega

def witnessSet (m t : ℕ) (D : Finset ℕ) :=
  ∀ j ≤ levels m, ∃ i ∈ D, i ∈ segmentAt j ∧ atDigit m t i=true

theorem witnessed {D : Finset ℕ} (witness : witnessSet m t D) : pass m t := by
  constructor
  · obtain ⟨k,_,mem,bit⟩ := witness 0 (by omega)
    exact ⟨k,(mem_Ioc.mp mem).1,(mem_Ioc.mp mem).2,bit⟩
  intro j h
  obtain ⟨k,_,mem,bit⟩ := witness (j+1) h
  exact ⟨k,(mem_Ioc.mp mem).1,(mem_Ioc.mp mem).2,bit⟩

theorem witness_completion {D : Finset ℕ} (late : 28 ≤ m) (witness : witnessSet m t D)
    (same : ∀ j ∈ D, atDigit m t j=atDigit m u j) (fit : u ≤ 2^(m-1)) : Full m u := by
  apply pass_full late fit
  apply witnessed (D:=D)
  intro j hj
  obtain ⟨k,keep,mem,bit⟩ := witness j hj
  exact ⟨k,keep,mem,(same k keep).symm.trans bit⟩

theorem witness_exists (ok : pass m t) :
    ∃ D : Finset ℕ, D.card ≤ levels m+1 ∧ witnessSet m t D := by
  have pick : ∀ j ≤ levels m, ∃ k, k ∈ segmentAt j ∧ atDigit m t k=true := by
    intro j seen
    cases j with
    | zero =>
      obtain ⟨k,lo,hi,bit⟩ := ok.1
      exact ⟨k,mem_Ioc.mpr ⟨lo,hi⟩,bit⟩
    | succ j =>
      obtain ⟨k,lo,hi,bit⟩ := ok.2 j seen
      exact ⟨k,mem_Ioc.mpr ⟨lo,hi⟩,bit⟩
  choose! mark use using pick
  refine ⟨(range (levels m+1)).image mark,card_image_le.trans (card_range _).le,?_⟩
  intro j seen
  exact ⟨mark j,mem_image_of_mem _ (mem_range.mpr (by omega)),use j seen⟩

theorem witness_minimum {D : Finset ℕ} (witness : witnessSet m t D) :
    levels m+1 ≤ D.card := by
  choose! mark keep read using witness
  rw [← card_range (levels m+1)]
  apply card_le_card_of_injOn mark
  · exact fun j h => keep j (mem_range_succ_iff.mp h)
  intro i first j second eq
  by_contra ne
  have pos := (read i (mem_range_succ_iff.mp first)).1
  rw [eq] at pos
  exact disjoint_left.mp (separate_segments ne) pos (read j (mem_range_succ_iff.mp second)).1

theorem witness_exact (ok : pass m t) :
    ∃ D : Finset ℕ, D.card=levels m+1 ∧ witnessSet m t D := by
  obtain ⟨D,size,used⟩ := witness_exists ok
  exact ⟨D,size.antisymm (witness_minimum used),used⟩

end Stripes.Group3
