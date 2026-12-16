import LastSplit

/-! An integer spectrum just two units above the minimum has room for
one reflected pair of holes. There are only three locations for it. -/
namespace BinarySlices
open Finset

def ceiling (n : ℕ) := 2^(n+2)+1

noncomputable def omitPair (n a : ℕ) :=
  grid (ceiling n) \ {(a:ℝ), ((ceiling n - a : ℕ) : ℝ)}

variable {V : Type} {S : Finset V} {w : V → ℝ} {n : ℕ}

theorem hole_forces (size : S.card = n+2) (int : integerWeights w)
    (sep : apart w S 1) (total : mass w S = (2:ℝ)^(n+2)+1)
    {a : ℕ} (low : a ≤ 2^(n+1)) (missing : (a:ℝ) ∉ spectrum w S) :
    spectrum w S = omitPair n a := by
  have middle : ceiling n = 2^(n+1)*2+1 := by rw [ceiling,pow_succ _ (n+1)]
  have eq : mass w S = (ceiling n : ℝ) := by simp [total,ceiling]
  have other : ((ceiling n - a : ℕ) : ℝ) ∉ spectrum w S := by
    intro h
    have z := reflection h
    rw [eq,Nat.cast_sub (by omega : a ≤ ceiling n),sub_sub_cancel] at z
    exact missing z
  exact two_gaps (subset_grid int eq.le)
    (by rw [sums_count one_pos sep,size,ceiling]) (by omega) (by omega) missing other

theorem one_of_three (size : S.card = n+2) (int : integerWeights w)
    (sep : apart w S 1) (total : mass w S = (2:ℝ)^(n+2)+1) :
    spectrum w S = omitPair n 1 ∨
    spectrum w S = omitPair n (2^n) ∨
    spectrum w S = omitPair n (2^(n+1)) := by
  have non (i) (_ : i ∈ S) : 0 ≤ w i := by
    obtain ⟨m,h⟩ := int i
    rw [h]
    exact Nat.cast_nonneg _
  by_cases dom : dominates w S 1
  · rcases dominant_hole size non sep total dom with a|b
    · exact .inr (.inr (hole_forces size int sep total le_rfl (by simpa using a)))
    · exact .inr (.inl (hole_forces size int sep total
        (by rw [pow_succ];omega : 2^n ≤ 2^(n+1)) (by simpa using b)))
  left
  apply hole_forces size int sep total (Nat.two_pow_pos _)
  intro h
  obtain ⟨A,sub,read⟩ := attained.mp h
  have live : A.Nonempty := ne_empty_iff_nonempty.mp fun e => by simp [e,mass] at read
  obtain ⟨i,hi⟩ := live
  have le : w i ≤ mass w A := single_le_sum (f:=w) (fun j hj => non _ (sub hj)) hi
  exact dom (small_minimum non one_pos sep (by rw [size,mul_one,total])
    ⟨i,sub hi,by norm_num at read;linarith⟩)

theorem outside (n : ℕ) : spectrum edge (range (n+2)) = omitPair n 1 := by
  rw [outer_gaps _ (by omega),omitPair,ceiling]
  simp

theorem center (n : ℕ) :
    spectrum (bumped (n+1) 2) (range (n+2)) = omitPair n (2^(n+1)) := by
  have e : ceiling n - 2^(n+1) = 2^(n+1)+1 := by
    rw [ceiling,pow_succ _ (n+1)]
    omega
  rw [inner_gaps (n+1),omitPair,e,ceiling]
  simp

#print axioms one_of_three
end BinarySlices
