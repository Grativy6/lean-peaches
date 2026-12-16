import Lift

/-! Which residual totals are possible on a grid? Work backwards
through the target total, sending half rounded up to the previous row. -/
namespace BinarySlices
open Finset

variable {r : ℕ → ℝ} {n e u : ℕ} {d : ℝ}

theorem Rules.failure (h : Rules r n) (three : 3 ≤ n) (pos : 0 < d)
    (small : mass r (range n) < 2*d) : Failure (raised r d) n d := by
  have two : 2 ≤ n := by omega
  refine ⟨three,h.increasing pos,?_,pos,h.separated pos,?_,?_⟩
  · intro i hi
    have z := h.minimum pos (singleton_subset_iff.mpr hi) (singleton_nonempty _)
    simp only [mass,sum_singleton] at z
    linarith [z.1,z.2]
  · intro dom
    have at2 := dom 2 (mem_range.mpr three)
    have eq : smaller (raised r d) (range n) 2 = range 2 := by
      ext i
      simp only [smaller,mem_filter,mem_range]
      constructor
      · rintro ⟨lt,lt'⟩
        exact ((h.increasing pos).lt_iff_lt (mem_range.mpr lt) (mem_range.mpr three)).mp lt'
      intro lt
      have mem : i < n := by omega
      exact ⟨mem,h.increasing pos (mem_range.mpr mem) (mem_range.mpr three) lt⟩
    rw [eq] at at2
    linarith [(h.position le_rfl three d).2]
  rw [raised_sum r d n two]
  linarith

def integral (r : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ i ∈ range n, ∃ a : ℕ, r i = a

theorem integral_raised (h : integral r n) (u : ℕ) : integral (raised r u) n := by
  intro i hi
  obtain ⟨a,e⟩ := h i hi
  unfold raised edge
  rw [e]
  split
  · exact ⟨2*u+a,by norm_num⟩
  split
  · exact ⟨3*u+a,by norm_num⟩
  exact ⟨2^i*u+a,by norm_num⟩

/-- The minimum positive excess uses first increment zero.
Every larger excess can use first increment one. -/
theorem increments (two : 2 ≤ n) (bit : ℕ) (small : bit ≤ 1)
    (lo : 2^(n-2) + bit ≤ e) (eq : bit = 0 → e = 2^(n-2)) :
    ∃ r : ℕ → ℝ, Rules r n ∧ integral r n ∧ r 0 = bit ∧ mass r (range n) = e := by
  induction n,two using Nat.le_induction generalizing e with
  | base =>
    have diff : bit ≤ e-bit := by norm_num at lo; omega
    let f (i : ℕ) : ℝ := if i=0 then bit else (e-bit : ℕ)
    have a : f 0 = bit := by simp [f]
    have b : f 1 = (e-bit : ℕ) := by simp [f]
    refine ⟨f,⟨by rw [a];exact Nat.cast_nonneg _,?_,fun i low high => by omega⟩,
      ?_,a,?_⟩
    · rw [a,b]
      exact_mod_cast diff
    · intro i _
      exact ⟨if i = 0 then bit else e-bit,by simp [f,apply_ite Nat.cast]⟩
    rw [mass,show range 2 = ({0,1} : Finset ℕ) by decide]
    simp [a,b]
    exact_mod_cast (show bit+(e-bit)=e by omega)
  | succ n two ih =>
    rw [show n+1-2 = n-2+1 by omega,pow_succ] at lo eq
    let z := (e+1)/2
    have lower : 2^(n-2)+bit ≤ z := by unfold z;omega
    have upper : bit = 0 → z=2^(n-2) := by unfold z;omega
    obtain ⟨f,h,ints,first,total⟩ := ih lower upper
    let g (i : ℕ) : ℝ := if i=n then (e-z : ℕ) else f i
    have prior (i : ℕ) (lt : i < n) : g i = f i := by simp [g,ne_of_lt lt]
    have sums (i : ℕ) (le : i ≤ n) : mass g (range i) = mass f (range i) :=
      sum_congr rfl fun j hj => prior _ ((mem_range.mp hj).trans_le le)
    have at_n : g n = (e-z : ℕ) := by simp [g]
    have at_zero : g 0 = bit := (prior _ (by omega)).trans first
    refine ⟨g,⟨?_,?_,?_⟩,?_,at_zero,?_⟩
    · rw [at_zero];exact Nat.cast_nonneg _
    · rw [prior 0 (by omega), prior 1 (by omega)]
      exact h.2.1
    · intro i l hi
      by_cases same : i=n
      · subst i
        rw [at_n,sums n le_rfl,total,at_zero]
        have x : z ≤ e-z+bit := by unfold z; omega
        have y : e-z ≤ z := by unfold z; omega
        exact ⟨sub_le_iff_le_add.mpr (by exact_mod_cast x),by exact_mod_cast y⟩
      have lt : i < n := by omega
      rw [sums i lt.le,prior i lt,prior 0 (by omega)]
      exact h.2.2 i l lt
    · intro j hj
      have le := mem_range.mp hj
      by_cases same : j=n
      · exact ⟨e-z,same ▸ at_n⟩
      rw [prior j (by omega)]
      exact ints j (mem_range.mpr (by omega))
    have add : mass g (range (n+1)) = mass g (range n) + g n := sum_range_succ _ _
    rw [add,sums n le_rfl,total,at_n]
    exact_mod_cast (show z+(e-z)=e by unfold z;omega)

#print axioms Rules.failure
#print axioms increments
end BinarySlices
