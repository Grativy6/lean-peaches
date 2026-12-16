import SevenBins

/-! At four losses B and C can both be short one copy of residues 0 through
5. This also tests the timing of the prime report and of the histogram. -/
namespace LostDigits
open Finset Seven BinarySlices.Ticket CleanPeaches.CorpusReceipt

theorem match_four {m : ℕ} (hm : 16 ≤ m) (h : m%7 = 2) :
    hist 7 (row m 1 \ Icc (m-1) (m+3)) = hist 7 (row m 2 \ Icc 0 3) := by
  let B : Finset ℕ := {3*m+1,m-1,m,m+1,m+2,m+3}
  let C : Finset ℕ := {0,1,2,3,2*m,2*m+1}
  have b : row m 1 \ Icc (m-1) (m+3) = full m \ B := by
    ext x
    simp only [row,b_holes,B,mem_sdiff,mem_insert,mem_singleton,mem_Icc,full,mem_range]; omega
  have c : row m 2 \ Icc 0 3 = full m \ C := by
    ext x
    simp only [row,c_holes,C,mem_sdiff,mem_insert,mem_singleton,mem_Icc,full,mem_range]; omega
  have b' : B ⊆ full m := by
    intro x hx
    simp only [B,mem_insert,mem_singleton] at hx
    rw [full,mem_range]; omega
  have c' : C ⊆ full m := by
    intro x hx
    simp only [C,mem_insert,mem_singleton] at hx
    rw [full,mem_range]; omega
  rw [b,c]
  funext r
  let f := fun x : ℕ => if x % 7 = r then 1 else (0:ℕ)
  have same := (sum_sdiff (f:=f) b').trans (sum_sdiff (f:=f) c').symm
  have eq : ∑ x ∈ B, f x = ∑ x ∈ C, f x := by
    unfold B C
    simp (disch := simp only [mem_insert,mem_singleton]; omega) only [sum_insert,sum_singleton]
    unfold f
    rw [show (3*m+1)%7 = 0%7 by omega,show (m-1)%7 = 1%7 by omega,h,
      show (m+1)%7 = 3%7 by omega,show (m+2)%7 = (2*m)%7 by omega,
      show (m+3)%7 = (2*m+1)%7 by omega]
  rw [eq] at same
  exact Nat.add_right_cancel same

theorem cut_four {m d : ℕ} (hm : 16 ≤ m) (hd : 4 ≤ d) :
    stretch d (row m 1) (row m 1 \ Icc (m-1) (m+3)) ∧
    stretch d (row m 2) (row m 2 \ Icc 0 3) := by
  constructor
  · apply trim
    have sub : Icc (m-1) (m+3) ∩ row m 1 ⊆ (Icc (m-1) (m+3)).erase m := by
      intro x hx
      obtain ⟨x1,x2⟩ := mem_inter.mp hx
      exact mem_erase.mpr ⟨(present.mp x2).2.1,x1⟩
    apply (card_le_card sub).trans
    rw [card_erase_of_mem (mem_Icc.mpr ⟨by omega,by omega⟩),Nat.card_Icc]
    omega
  apply trim
  apply (card_le_card inter_subset_left).trans
  rw [Nat.card_Icc]; omega

theorem seven_limit (n d : ℕ) : reads 7 (6*n+4) d ↔ d ≤ 3 := by
  refine ⟨fun ok => ?_,seven_safe n d⟩
  by_contra! e
  have hm : 16 ≤ 2^(6*n+4) := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ 6*n+4 by omega)
  have h : 2^(6*n+4)%7 = 2 := by have := BinarySlices.periodic n; omega
  obtain ⟨b,c⟩ := cut_four hm e
  exact (by decide : (1:Model) ≠ 2) ((reads_iff ..).mp ok 1 2 _ _ (blind n 1 2) b c
    (match_four hm h))

theorem seven_least (n d : ℕ) (he : d ≤ 3) :
    IsLeast {q | 0 < q ∧ reads q (6*n+4) d} 7 := by
  refine ⟨⟨by decide,seven_safe n d he⟩,?_⟩
  rintro q ⟨pos,good⟩
  by_contra! h
  apply too_small n q pos h
  apply (decodes_iff ..).mpr
  intro i j prime eq
  have uncut (s : Finset ℕ) : stretch d s s := by simp [stretch,scattered]
  exact (reads_iff ..).mp good i j _ _ prime (uncut _) (uncut _) eq

theorem six_ten : ¬reads 10 4 2 := by
  intro h
  obtain ⟨r,s,a,b,_,_,_,eq⟩ := centered (m:=16) (t:=2) (d:=2) (q:=10)
    (by decide) (by decide) (by decide) (by decide)
  exact (by decide : (0:Model) ≠ 2) ((reads_iff ..).mp h 0 2 r s (blind 0 0 2) a b eq)

theorem seven_beats_ten : reads 7 4 2 ∧ ¬reads 10 4 2 ∧ reads 20 4 2 :=
  ⟨seven_safe 0 2 (by decide),six_ten,
    (total 2 5 2 (by decide)).mpr (by decide) 4 (by decide)⟩
end LostDigits
