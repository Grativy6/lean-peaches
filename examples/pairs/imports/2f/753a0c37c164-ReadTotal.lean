import ActualTotal

namespace OneCount
open BinarySlices Finset

-- A at t uses an ordinary binary index t, t-1 or t-2.
def offset (t : ℕ) := if t%4 = 0 then t else if t%4 = 1 then t-2 else t-1
def source (m : ℕ) (i : Row) (t : ℕ) :=
  if i=0 then offset t else if i=1 ∧ m<t then t-1 else t

theorem edge_offset {t : ℕ} (ne : t ≠ 1) : mass edge (mask (offset t)) = t := by
  have eq : offset t + (if offset t%2=1 then 1 else 0) +
      (if offset t/2%2=1 then 1 else 0) = t := by
    unfold offset
    split_ifs <;> omega
  rw [edge_value]
  exact_mod_cast eq

theorem upper_bit {e z : ℕ} (a : 2^e ≤ z) (b : z < 2*2^e) : e ∈ mask z := by
  have u : z-2^e < 2^e := by omega
  have ne : e ∉ mask (z-2^e) := fun h => (Nat.lt_irrefl _ (mem_range.mp (fits u h)))
  simp only [mask,List.mem_toFinset,Nat.mem_bitIndices] at *
  rw [←Nat.add_sub_of_le a,Nat.testBit_two_pow_add_eq]
  simp [ne]

theorem witness {e t : ℕ} (h : t ≤ 2*2^e) (i : Row) (ne : t ≠ Seven.left (2^e) i) :
    picks e i t (pop (source (2^e) i t)) := by
  have sm : source (2^e) i t ≤ t := by unfold source offset;split_ifs <;> omega
  have sub : mask (source (2^e) i t) ⊆ range (e+2) := by
    apply fits
    rw [pow_add]
    have pos : 0 < 2^e := by positivity
    norm_num
    omega
  refine ⟨_,sub,?_,pop_card _⟩
  fin_cases i
  · exact edge_offset ne
  · change t ≠ 2^e at ne
    change mass (weights e B) (mask (source (2^e) B t)) = t
    simp only [weights,source,B,show (1:Row) ≠ 0 by decide,ite_false,ite_true,true_and,eq_self]
    rcases lt_or_gt_of_ne ne with u|u
    · rw [ite_eq_right (by omega),twice_prefix (fits (by rw [pow_succ];omega)),raised,
        ite_eq_right (show e ∉ mask t from fun k => (Nat.lt_irrefl _ (mem_range.mp (fits u k)))),add_zero]
    · rw [ite_eq_left u,twice_prefix (fits (by rw [pow_succ];omega)),raised,
        ite_eq_left (upper_bit (by omega) (by omega))]
      have : 0 < 2^e := by positivity
      rw [Nat.cast_sub (by omega : 1 ≤ t),Nat.cast_one,sub_add_cancel]
  · change t ≠ 2*2^e at ne
    change mass (bumped (e+1) 2) (mask t) = t
    rw [previous (fits (by rw [pow_succ];omega)),value]

theorem lower_read {e t : ℕ} (h : t ≤ 2*2^e) (i : Row) (k : ℕ) :
    picks e i t k ↔ t ≠ Seven.left (2^e) i ∧ k = pop (source (2^e) i t) := by
  constructor
  · intro hit
    have ne := (Seven.present.mp ((actual e i t).mp ⟨k,hit⟩)).2.1
    obtain ⟨u,sub,eq,sz⟩ := hit
    obtain ⟨v,inc,wt,num⟩ := witness h i ne
    have same := only_source (inject e i) inc sub (eq.trans wt.symm)
    exact ⟨ne,sz.symm.trans ((congrArg Finset.card same).trans num)⟩
  · rintro ⟨ne,rfl⟩
    exact witness h i ne

-- The complementary choice has the complementary cardinality.
theorem upper_read {e t : ℕ} (h : t ≤ 2*2^e) (i : Row) (k : ℕ) :
    picks e i (top e-t) k ↔
    t ≠ Seven.left (2^e) i ∧ k = e+2-pop (source (2^e) i t) := by
  have a : t ≤ top e := by unfold top;omega
  constructor
  · intro hit
    have inv := reflected hit (Nat.sub_le _ _)
    rw [Nat.sub_sub_self a,lower_read h] at inv
    have := bounded hit
    exact ⟨inv.1,by omega⟩
  · rintro ⟨ne,rfl⟩
    exact reflected (witness h i ne) a

end OneCount
