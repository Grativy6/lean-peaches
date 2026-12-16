import First

/-! Recover the boundary pattern from local rank ceilings. The ceiling
for one weight will come from counting subsets of its smaller weights. -/
namespace BinarySlices
open Finset

variable {V : Type} {w : V → ℝ} {d : ℝ}

def edgeProfile (w : V → ℝ) (S : Finset V) (d : ℝ) : Prop :=
  ∀ i ∈ S, w i = edge (smaller w S i).card * d

def boundedRanks (w : V → ℝ) (S : Finset V) (d : ℝ) : Prop :=
  ∀ i ∈ S, w i ≤ ((2:ℝ)^(smaller w S i).card + 1)*d

theorem from_ranks (S : Finset V) (pos : 0 < d) (spaced : apart w S d)
    (big : ∀ i ∈ S, 2*d ≤ w i) (bound : boundedRanks w S d) :
    edgeProfile w S d ∧ (2 ≤ S.card → mass w S = ((2:ℝ)^S.card+1)*d) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with nil|live
    · simp [nil,edgeProfile]
    obtain ⟨x,hx,top⟩ := exists_max_image S w live
    let R := S.erase x
    have sub : R ⊆ S := erase_subset _ _
    have lt (i : V) (hi : i ∈ R) : w i < w x := by
      obtain ⟨ne,mem⟩ := mem_erase.mp hi
      exact strict_weights pos spaced mem hx ne.symm (top i mem)
    have below : smaller w S x = R := by
      apply Subset.antisymm
      · intro i hi
        obtain ⟨mem,sm⟩ := mem_filter.mp hi
        exact mem_erase.mpr ⟨fun e => sm.ne (congrArg w e),mem⟩
      exact fun i hi => mem_filter.mpr ⟨sub hi,lt _ hi⟩
    have unchanged (i : V) (hi : i ∈ R) : smaller w R i = smaller w S i := by
      ext j
      simp only [smaller,R,mem_filter,mem_erase]
      exact ⟨fun a => ⟨a.1.2,a.2⟩,fun a =>
        ⟨⟨fun e => (a.2.trans (lt i hi)).ne (congrArg w e),a.1⟩,a.2⟩⟩
    have rem : apart w R d :=
      fun A ha B hb => spaced A (ha.trans sub) B (hb.trans sub)
    have smallerCap : boundedRanks w R d := by
      intro i hi
      rw [unchanged i hi]
      exact bound i (sub hi)
    obtain ⟨pattern,total⟩ := ih R (erase_ssubset hx) rem
      (fun i hi => big i (sub hi)) smallerCap
    have card : S.card = R.card+1 := (card_erase_add_one hx).symm
    have split : w x + mass w R = mass w S := add_sum_erase _ _ hx
    have cap := bound x hx
    rw [below] at cap
    have last : w x = edge R.card*d ∧
        (2 ≤ S.card → mass w S = ((2:ℝ)^S.card+1)*d) := by
      by_cases z : R.card = 0
      · rw [z] at cap ⊢
        norm_num [edge] at cap ⊢
        exact ⟨le_antisymm cap (big x hx),fun h => by omega⟩
      have many : 2 ≤ S.card := by omega
      have ge := lower_mass many pos spaced big
      rw [card,pow_succ] at ge ⊢
      by_cases one : R.card = 1
      · obtain ⟨y,eq⟩ := card_eq_one.mp one
        have h := pattern y (by simp [eq])
        have empty : smaller w R y = ∅ := by simp [smaller,eq]
        rw [empty] at h
        rw [eq] at split
        rw [one] at cap ge ⊢
        norm_num [edge,mass] at h cap ge split ⊢
        constructor <;> linarith
      have twice : 2 ≤ R.card := by omega
      have fixed := total twice
      have diff : ({x} : Finset V) ≠ R := by
        intro same
        have : x ∈ R := same ▸ mem_singleton_self _
        exact (mem_erase.mp this).1 rfl
      have sides := spaced {x} (singleton_subset_iff.mpr hx) R sub diff
      have singleton : mass w {x} = w x := by simp [mass]
      rw [singleton] at sides
      rw [beyond twice]
      rcases sides with a|a <;> constructor <;> intros <;> linarith
    refine ⟨?_,last.2⟩
    intro i hi
    by_cases same : i=x
    · rw [same,below,last.1]
    have mem : i ∈ R := mem_erase.mpr ⟨same,hi⟩
    rw [← unchanged i mem]
    exact pattern i mem

#print axioms from_ranks
end BinarySlices
