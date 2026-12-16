import PrimeTicket

/-! The three-visit case has no collisions on the prime view. Four and
five each require one bit. Six is the first requiring two. -/
namespace BinarySlices.Ticket
open Finset CleanPeaches.CorpusReceipt

theorem full_three :
    2 ∈ view 1 0 ∧ 5 ∈ view 1 0 ∧ 2 ∉ view 1 1 ∧
    5 ∈ view 1 1 ∧ 5 ∉ view 1 2 := by
  have a : view 1 0 = primeView (grid 9) := outer_primes (by decide : 2 ≤ 3)
  have b : view 1 1 = primeView (omitPair 1 2) := congrArg primeView (quarter 1)
  have c : view 1 2 = primeView (omitPair 1 4) := congrArg primeView (center 1)
  rw [a,b,c]
  constructor
  · exact ⟨by decide,on_grid (by decide)⟩
  refine ⟨⟨by decide,on_grid (by decide)⟩,?_,?_,?_⟩
  · intro h
    exact (mem_sdiff.mp h.2).2 (mem_insert_self ..)
  · exact ⟨by decide,mem_sdiff.mpr ⟨on_grid (by decide),by norm_num [ceiling]⟩⟩
  intro h
  exact (mem_sdiff.mp h.2).2 (by norm_num [ceiling])

theorem zero_bit : possible 1 0 := by
  obtain ⟨a,b,c,d,e⟩ := full_three
  have ab : view 1 0 ≠ view 1 1 := fun h => c (h ▸ a)
  have ac : view 1 0 ≠ view 1 2 := fun h => e (h ▸ b)
  have bc : view 1 1 ≠ view 1 2 := fun h => e (h ▸ d)
  refine ⟨fun _ => 0,(decodes_iff ..).mpr ?_⟩
  intro i j eq _
  fin_cases i <;> fin_cases j
  · rfl
  · exact (ab eq).elim
  · exact (ac eq).elim
  · exact (ab eq.symm).elim
  · rfl
  · exact (bc eq).elim
  · exact (ac eq.symm).elim
  · exact (bc eq.symm).elim
  · rfl

theorem examples :
    possible 1 0 ∧ (possible 2 1 ∧ ¬possible 2 0) ∧
    (possible 3 1 ∧ ¬possible 3 0) ∧ (possible 4 2 ∧ ¬possible 4 1) := by
  have some2 : ¬closed 2 := by unfold closed;decide +kernel
  have some3 : ¬closed 3 := by unfold closed;decide +kernel
  have both : closed 4 := by unfold closed;decide +kernel
  refine ⟨zero_bit,⟨⟨exceptional,one_bit (by decide) some2⟩,zero_fails (by decide)⟩,
    ⟨⟨exceptional,one_bit (by decide) some3⟩,zero_fails (by decide)⟩,?_⟩
  rw [bits (by decide),bits (by decide)]
  simp [both]

theorem every_six (k b : ℕ) :
    possible (6*k+4) b ↔ 2 ≤ b := by
  let n := 6*k+4
  have lo : 2 ≤ n := by unfold n;omega
  have same (i : Model) : view n i = primeView (grid (ceiling n)) := by
    fin_cases i
    · exact all_six k (card_range (n+2)) edge_int (edge_works _ (by omega : 2 ≤ n+2)).2
        (edge_works _ (by omega : 2 ≤ n+2)).1
    · exact all_six k (card_range (n+2)) (twice_int n) (twice_sep n) (twice_sum n)
    · apply all_six k (card_range (n+2)) (bump_int (n+1) 2) (bump_sep _ _)
      change mass (bumped (n+1) 2) (range (n+2)) = (2:ℝ)^(n+2)+1
      rw [bump_total];norm_num;ring
  have equal : closed n :=
    ⟨(zero_one lo).mp ((same 0).trans (same 1).symm),
     (zero_two lo).mp ((same 0).trans (same 2).symm)⟩
  rw [bits lo]
  exact ⟨fun h => h.2 equal,fun two => ⟨by omega,fun _ => two⟩⟩

#print axioms examples
#print axioms every_six
end BinarySlices.Ticket
