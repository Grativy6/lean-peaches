import NamedFailures

noncomputable section
namespace Stripes.Continue
open Frequency Density Run Reflection
open Window.Settling (cleared)

variable {k x a d n p l : ℕ}

/-- If even one extension separates, the right child never keeps
    a three in this class. One more bit determines all its outcomes. -/
theorem from_separation (t : Transfer x a n p d) (keep : leftIndex x a d=2)
    (rem : k%2^d=x%2^d) :
    (costAt k a d=if highBits k d%2=highBits x d%2 then 0 else 2) ∧
    (∀ l, ChildPair a d k l → costAt k a d=costAt l a d) := by
  obtain ⟨u,v,rule,_,_,_,compare⟩ := prediction t
  have start := congrArg Prod.fst (rule.2.2 x rfl)
  unfold leftIndex at keep
  rw [Prod.fst,keep] at start
  have pair : u%2=v%2 ∧ highBits x d%2=u%2 := by
    unfold outcome at start
    split_ifs at start <;> simp at start; omega
  constructor
  · rw [rule.cost t rem]
    have low : highBits k d < 4 := Nat.mod_lt _ (by decide)
    have test : highBits k d ∈ paid u v ↔ highBits k d%2≠highBits x d%2 := by
      rw [paid,Finset.mem_filter,Finset.mem_range,and_iff_right low,outcome,ite_eq_left pair.1,← pair.2]
      split
      · rename_i same
        exact iff_of_false (by decide) (fun h => h same)
      · exact iff_of_true rfl (by assumption)
    by_cases same : highBits k d%2=highBits x d%2
    · rw [ite_eq_left same,ite_eq_right (fun h => (test.mp h) same)]
    · rw [ite_eq_right same,ite_eq_left (test.mpr same)]
  intro l mirror
  by_contra fail
  have := (Finset.mem_filter.mp ((compare k l rem mirror).mp fail)).2
  unfold breaks at this
  omega

theorem shape58 : Shape 58 6 3 := ⟨by decide,by decide,by decide⟩

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

theorem control58 {x : ℕ} (sample : x=234959514 ∨ x=4060007839) :
    Transfer x 58 6 3 32 ∧ leftIndex x 58 32=2 := by
  have first : symbol x (58+2^32) (32+1)=3 := by
    apply third (c:=63) (h:=119) (by decide) (by decide) (by omega)
    · rcases sample with rfl|rfl <;> decide +kernel
    · decide +kernel
  have next : leftIndex x 58 32=2 := by
    apply read_one (a:=4294967354) (d:=34) (c:=65) (m:=1) (h:=121)
      (by decide) (by decide) (by omega)
    · apply linear_layer
      rcases sample with rfl|rfl <;> decide +kernel
    · decide +kernel
  exact ⟨continued shape58 (by decide) first,next⟩

theorem transfer58 :
    Transfer k 58 6 3 32 ↔ k%4294967296=234959514 ∨ k%4294967296=4060007839 := by
  have first := (control58 (Or.inl rfl)).1
  have next := (control58 (Or.inr rfl)).1
  constructor
  · intro t
    by_cases even : k%2=0
    · exact Or.inl ((shape58.named (by decide) (by decide) first.triple
        (by omega : k%2=234959514%2)).2.1.mp t.triple)
    exact Or.inr ((shape58.named (by decide) (by decide) next.triple
        (by omega : k%2=4060007839%2)).2.1.mp t.triple)
  · rintro (low|low)
    · exact first.move low.symm
    · exact next.move low.symm

theorem at_child58 (k : ℕ) :
    loss (cleared k) 4294967354 33 =
      if k%8589934592=4529926810 ∨ k%8589934592=8354975135 then 2 else 0 := by
  change costAt k 58 32=_
  by_cases yes : Transfer k 58 6 3 32
  · have eq : costAt k 58 32=if highBits k 32%2=0 then 0 else 2 := by
      rcases transfer58.mp yes with l|l
      · have ex := control58 (Or.inl rfl)
        exact (from_separation ex.1 ex.2 (k:=k) l).1
      · have ex := control58 (Or.inr rfl)
        exact (from_separation ex.1 ex.2 (k:=k) l).1
    have := transfer58.mp yes
    rw [eq,low_bits]
    split_ifs <;> omega
  · have := mt transfer58.mpr yes
    rw [absent shape58 (by decide) (by decide) yes,ite_eq_right (by omega)]

theorem unbroken58 (sum : (k+l)%8589934592=4294967353) :
    loss (cleared k) 4294967354 33=loss (cleared l) 4294967354 33 := by
  rw [at_child58,at_child58]
  split_ifs <;> omega

end Stripes.Continue
