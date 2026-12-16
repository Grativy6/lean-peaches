import Equality

/-! At exactly two spare units, 2,3,4,8,... preserves unit separation.
From three visits onward the third weight fails the dominance property. -/
namespace BinarySlices
open Finset

noncomputable def edge (i : ℕ) : ℝ :=
  if i = 0 then 2 else if i = 1 then 3 else 2^i

theorem min_two (i : ℕ) : 2 ≤ edge i := by
  unfold edge
  split
  · exact le_rfl
  rename_i ne
  split
  · norm_num
  simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 1 ≤ i)

theorem nonnegative (A : Finset ℕ) : 0 ≤ mass edge A :=
  sum_nonneg fun i _ => le_trans (by norm_num) (min_two i)

theorem has_two {A : Finset ℕ} (live : A.Nonempty) : 2 ≤ mass edge A := by
  obtain ⟨i,hi⟩ := live
  exact (min_two i).trans (single_le_sum (f:=edge)
    (fun j _ => le_trans (by norm_num) (min_two j)) hi)

theorem beyond {n : ℕ} (lo : 2 ≤ n) : edge n = 2^n := by
  simp [edge,show n ≠ 0 by omega,show n ≠ 1 by omega]

theorem cross {n : ℕ} (lo : 2 ≤ n) (total : mass edge (range n) = 2^n+1)
    {A B : Finset ℕ} (ha : A ⊆ range n) (hb : B ⊆ range n) :
    mass edge A + 1 ≤ mass edge (insert n B) ∨
    mass edge (insert n B) + 1 ≤ mass edge A := by
  have sum : mass edge (insert n B) = edge n + mass edge B :=
    sum_insert (fun h => notMem_range_self (hb h))
  rw [sum,beyond lo]
  by_cases full : A=range n
  · rw [full,total]
    rcases B.eq_empty_or_nonempty with z|h
    · right;rw [z];simp [mass]
    left
    linarith [has_two h]
  have rest : (range n \ A).Nonempty := sdiff_nonempty.mpr fun sub =>
    full (Subset.antisymm ha sub)
  have add : mass edge (range n \ A) + mass edge A = mass edge (range n) :=
    sum_sdiff ha
  left
  linarith [has_two rest,nonnegative B]

theorem initial : apart edge (range 2) 1 := by
  have cases2 (A : Finset ℕ) (h : A ⊆ range 2) :
      A = ∅ ∨ A = {0} ∨ A = {1} ∨ A = {0,1} :=
    (by decide +kernel : ∀ T ∈ (range 2).powerset, T = ∅ ∨ T = {0} ∨ T = {1} ∨ T = {0,1})
      _ (mem_powerset.mpr h)
  intro A ha B hb ne
  rcases cases2 _ ha with rfl|rfl|rfl|rfl <;>
    rcases cases2 _ hb with rfl|rfl|rfl|rfl <;> first | contradiction | norm_num [mass,edge]

theorem edge_works (n : ℕ) (lo : 2 ≤ n) :
    mass edge (range n) = 2^n+1 ∧ apart edge (range n) 1 := by
  induction n,lo using Nat.le_induction with
  | base =>
    have eq : range 2 = ({0,1} : Finset ℕ) := by decide
    exact ⟨by rw [eq];norm_num [mass,edge],initial⟩
  | succ n lo ih =>
    have expanded {T : Finset ℕ} (h : T ⊆ range n) :
        mass edge (insert n T) = edge n + mass edge T :=
      sum_insert (fun mem => notMem_range_self (h mem))
    constructor
    · rw [range_add_one,expanded (Subset.refl _),beyond lo,ih.1,pow_succ]
      ring
    have split (T : Finset ℕ) (h : T ⊆ range (n+1)) :
        T ⊆ range n ∨ ∃ U ⊆ range n, insert n U = T := by
      have mem (i : ℕ) (hi : i ∈ T) (ne : i ≠ n) : i ∈ range n := by
        have := mem_range.mp (h hi)
        exact mem_range.mpr (by omega)
      by_cases seen : n ∈ T
      · right
        refine ⟨T.erase n,?_,insert_erase seen⟩
        intro i hi
        exact mem i (mem_erase.mp hi).2 (mem_erase.mp hi).1
      left
      exact fun i hi => mem i hi (fun e => seen (e ▸ hi))
    intro A ha B hb ne
    rcases split A ha with a|⟨S,a,rfl⟩ <;> rcases split B hb with b|⟨T,b,rfl⟩
    · exact ih.2 _ a _ b ne
    · exact cross lo ih.1 a b
    · exact (cross lo ih.1 b a).symm
    have diff : S ≠ T := fun e => ne (e ▸ rfl)
    rw [expanded a,expanded b]
    rcases ih.2 _ a _ b diff with x|x
    · left;linarith
    right;linarith

theorem sharp (n : ℕ) (lo : 3 ≤ n) :
    mass edge (range n) = 2^n+1 ∧ apart edge (range n) 1 ∧
    2 ∈ range n ∧ edge 2 < mass edge (smaller edge (range n) 2) := by
  obtain ⟨a,b⟩ := edge_works n (by omega)
  have sub : ({0,1} : Finset ℕ) ⊆ smaller edge (range n) 2 := by
    apply insert_subset
    · exact mem_filter.mpr ⟨mem_range.mpr (by omega),by norm_num [edge]⟩
    exact singleton_subset_iff.mpr
      (mem_filter.mpr ⟨mem_range.mpr (by omega),by norm_num [edge]⟩)
  have le := sum_le_sum_of_subset_of_nonneg sub (f:=edge)
    (fun i _ _ => le_trans (by norm_num) (min_two i))
  refine ⟨a,b,mem_range.mpr lo,lt_of_lt_of_le ?_ le⟩
  norm_num [edge]

#print axioms sharp
end BinarySlices
