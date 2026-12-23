import ReflectedCount
import MirrorControls

noncomputable section
namespace Stripes.Reflection
open Run Frequency Density Window.Settling Finset
open scoped Classical

variable {a n p k l d e u v i : ℕ}

theorem Joined.at_split (row : Joined a n d e u v) (g : Shape a n p) (k : ℕ) :
    (loss (cleared k) a d=0 ∨ loss (cleared k) a d=2) ∧
      (loss (cleared k) a d=2 ↔ k%2^d ∈ losing a d) := by
  by_cases seed : Seed k a d
  · have rem : k%2^d=(k%2^d)%2^d := (Nat.mod_mod _ _).symm
    have eq := (same_place g seed rem).2.2
    rw [losing,mem_filter,mem_range,eq,and_iff_right (Nat.mod_lt k (Nat.two_pow_pos _))]
    exact ⟨by rw [loss_of_payment row.start seed];split <;> simp,Iff.rfl⟩
  have miss := mt (row.entry k d).mpr seed
  have keep := row.off row.lo miss
  have projected : ¬(d=d ∧ (k%2^d%2^e=u ∨ k%2^d%2^e=v)) := by
    have le : e ≤ d := by have := row.width;omega
    rwa [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 le)]
  rw [losing,mem_filter,row.off row.lo projected,keep]
  simp

theorem Joined.law (row : Joined a n d e u v) (g : Shape a n p) (k : ℕ) (lo : a < 2^i) :
    loss (cleared k) a i=if i=d ∧ k%2^d ∈ losing a d then 2 else 0 := by
  by_cases same : i=d
  · subst i
    have test := row.at_split g k
    split
    · rename_i h
      exact test.2.mpr h.2
    · rename_i h
      exact test.1.resolve_right (fun hit => h ⟨rfl,test.2.mp hit⟩)
  rw [row.off lo (by omega : ¬(i=d ∧ (k%2^e=u ∨ k%2^e=v))),ite_eq_right (by simp [same])]

/-- The d-bit rule for a whole address, independent of the parity.
    In the six-word case the two complementary transfer words are
    identified by the additional conclusion in Joined.exception. -/
theorem four_or_six (g : Shape a n p) :
    ∃ d e u v, Joined a n d e u v ∧
      ((losing a d).card=4 ∨ (losing a d).card=6) ∧
      (∀ k i, a < 2^i → loss (cleared k) a i=if i=d ∧ k%2^d ∈ losing a d then 2 else 0) ∧
      (∀ k l, Paired a d k l → (k%2^d ∈ losing a d ↔ l%2^d ∈ losing a d)) := by
  obtain ⟨d,e,u,v,row⟩ := joined g
  refine ⟨d,e,u,v,row,(count g row).imp (fun h => h.2.2.2) (fun h => h.2.2.2),?_,?_⟩
  · exact fun k _ lo => row.law g k lo
  intro k l pair
  rw [← (row.at_split g k).2,← (row.at_split g l).2,(reflect g row.lo pair).2.1]

/-- A precision increase alone cannot replace the shape hypothesis. -/
theorem fails_outside (e : ℕ) (wide : 10 ≤ e) :
    ∃ k l, Paired 138 e k l ∧ Paired 10 7 k l ∧
      loss (cleared k) 10 7=loss (cleared l) 10 7 ∧
      loss (cleared k) 138 8=2 ∧ loss (cleared l) 138 8=0 := by
  obtain ⟨k,l,eq,results⟩ := Mirror.fails138 wide
  have both : Paired 138 e k l := by rw [Paired,eq];simp [Nat.ModEq]
  have short : (k+l)%128=137%128 := both.reduce (by omega : 7 ≤ e)
  exact ⟨k,l,both,by change (k+l)%128=9%128;omega,results⟩

end Stripes.Reflection
