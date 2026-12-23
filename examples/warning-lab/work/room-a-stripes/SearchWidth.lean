import LogDeficit

noncomputable section
namespace Stripes.Density
open Finset
open scoped Classical

/-- Total number of degree units beyond the first spare per disk. -/
def excess (k d : ℕ) := ∑ a ∈ range (2^d), (surplus k a d - 1)

theorem paid (k d : ℕ) : excess k d+1 ≤ (weakSet k d).card := by
  have step (a : ℕ) (lo : a < 2^d) :
      samples k a d + (surplus k a d-1) ≤
      size k a d + (if weak k a d then 1 else 0) := by
    have h := expanded (k:=k) lo
    unfold samples weak
    split_ifs <;> omega
  have total := Finset.sum_le_sum (s:=range (2^d)) (fun i h => step i (mem_range.mp h))
  rw [sum_add_distrib,sum_add_distrib,sample_total] at total
  rw [excess,weakSet,card_filter]
  have h := degree_total k d
  omega

theorem after_isolation {k d : ℕ} (single : k < 2^d) : excess k (d+1) ≤ excess k d := by
  rw [excess,excess,pow_succ,mul_two,sum_range_add,← sum_add_distrib]
  apply sum_le_sum
  intro a ha
  have low := mem_range.mp ha
  have f := budget k low
  have zero : rank k a d = 0 := Nat.div_eq_of_lt ((Nat.sub_le k a).trans_lt single)
  simp only [zero,ite_true,add_zero] at f
  rw [add_comm (2^d) a]
  omega

/-- The exceptional addresses at every depth up to N are drawn from
    one list built at h. Address numbers are compared as natural numbers. -/
def watch (k N h : ℕ) :=
  (range (2^h)).filter (fun a => a ≤ tri h+(N-h) ∨ rich k a h)

def allowance (N h : ℕ) := N-h + 2*tri h

theorem watched {k a d N h : ℕ} (lo : a < 2^d) (large : 4 ≤ h) (small : tri N < 2^h)
    (le : d ≤ N) (poor : weak k a d) : a ∈ watch k N h := by
  have cap := (tri_mono le).trans_lt small
  have short := (weak_low lo poor).trans_lt cap
  apply mem_filter.mpr
  refine ⟨mem_range.mpr short,?_⟩
  rcases confined lo cap large poor with x|x
  · exact Or.inl (by omega)
  · exact Or.inr ⟨poor.1,x.2⟩

theorem watch_bound (k N h : ℕ) : (watch k N h).card ≤ allowance N h + 1 := by
  have sub : watch k N h ⊆ range (tri h+(N-h)+1) ∪ richSet k h := by
    intro a ha
    obtain ⟨mem,low|big⟩ := mem_filter.mp ha
    · exact mem_union_left _ (mem_range_succ_iff.mpr low)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem,big⟩)
  have le := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at le
  have b := rich_bound k h
  unfold allowance
  omega

theorem effort {k N h : ℕ} (single : k < 2^N) (large : 4 ≤ h)
    (small : tri N < 2^h) (d : ℕ) : excess k d ≤ allowance N h := by
  have before (j : ℕ) (le : j ≤ N) : excess k j ≤ allowance N h := by
    have sub : weakSet k j ⊆ watch k N h := by
      intro a ha
      obtain ⟨mem,w⟩ := mem_filter.mp ha
      exact watched (mem_range.mp mem) large small le w
    exact Nat.le_of_succ_le_succ
      ((paid k j).trans ((card_le_card sub).trans (watch_bound _ _ _)))
  rcases le_total d N with le|le
  · exact before _ le
  induction d,le using Nat.le_induction with
  | base => exact before _ le_rfl
  | succ i hi ih =>
    have more := single.trans_le (Nat.pow_le_pow_right (by decide) hi)
    exact (after_isolation more).trans ih

/-- All other nodes are certified to have zero loss throughout their subtree. -/
def Visit (k N h a d : ℕ) : Prop :=
  2 ≤ size k a d ∧ (d < h ∨ 2 ≤ surplus k a d ∨ a ∈ watch k N h)

def frontier (k N h d : ℕ) := (range (2^d)).filter (fun a => Visit k N h a d)

theorem width {k N h d : ℕ} (single : k < 2^N) (large : 4 ≤ h)
    (small : tri N < 2^h) (later : h ≤ d) :
    (frontier k N h d).card ≤ 2*allowance N h + 1 := by
  let busy := (range (2^d)).filter (fun a => 2 ≤ surplus k a d)
  have sub : frontier k N h d ⊆ watch k N h ∪ busy := by
    intro a ha
    obtain ⟨mem,_,early|cost|flag⟩ := mem_filter.mp ha
    · omega
    · exact mem_union_right _ (mem_filter.mpr ⟨mem,cost⟩)
    · exact mem_union_left _ flag
  have busy_le : busy.card ≤ excess k d := by
    rw [show busy= _ from rfl,card_filter,excess]
    apply sum_le_sum
    intro a _
    split <;> omega
  have cnt := (card_le_card sub).trans (card_union_le _ _)
  have le := busy_le.trans (effort single large small _)
  have total := watch_bound k N h
  omega

end Stripes.Density
