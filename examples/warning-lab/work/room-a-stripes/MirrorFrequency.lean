import BrokenPair

noncomputable section
namespace Stripes.Continue
open Center Density Run Reflection Finset
open scoped Classical

variable {k l x a d p n u v : ℕ}

/-- A failure bit reads only the first of the two new allowance
    digits. The exact loss and the surviving child can need both. -/
abbrev breaks (u v i : ℕ) : Prop := i%2 ≠ u%2 ∧ i%2=v%2

def failures (u v : ℕ) := (range 4).filter (fun i => breaks u v i)

theorem counts (hu : u < 4) (hv : v < 4) :
    (failures u v).card=(if u%2=v%2 then 0 else 2) ∧
    (separated u v).card+(failures u v).card=2 := by
  have check : ∀ x y : Fin 4, (failures x.val y.val).card=
      (if x.val%2=y.val%2 then 0 else 2) ∧
      (separated x.val y.val).card+(failures x.val y.val).card=2 := by
    decide +kernel
  exact check ⟨u,hu⟩ ⟨v,hv⟩

theorem prediction (t : Transfer x a n p d) :
    ∃ u v, Routes x a d u v ∧
      (paid u v).card=2 ∧ (failures u v).card=(if u%2=v%2 then 0 else 2) ∧
      (separated u v).card+(failures u v).card=2 ∧
      ∀ k l, k%2^d=x%2^d → ChildPair a d k l →
        (costAt k a d≠costAt l a d ↔ highBits k d ∈ failures u v) := by
  have old := t.terms.1
  have short := two_more (by omega : 5 ≤ d)
  have more := tri_mono (Nat.le_succ (d+1))
  obtain ⟨u,hu,left⟩ := t.indicators more short 0
  obtain ⟨v,hv,right⟩ := t.indicators more short 1
  refine ⟨u,v,⟨hu,hv,?_⟩,(four_cases hu hv).1,(counts hu hv).1,(counts hu hv).2,?_⟩
  · intro k rem
    have now := t.move rem.symm
    have l := now.children le_rfl short 0 (by decide)
    have r := now.children le_rfl short 1 (by decide)
    rw [mul_zero,add_zero] at l
    rw [mul_one] at r
    exact decode (by omega) (by omega) (now.fork le_rfl short)
      (left k rem).1 (right k rem).1 (left k rem).2 (right k rem).2
  intro k l rem pair
  have eq := (comparison (t.move rem.symm) pair le_rfl short).2.1
  have bound : highBits k d < 4 := Nat.mod_lt _ (by decide)
  rw [eq,failures,mem_filter,mem_range,and_iff_right bound,breaks,
    (left k rem).1,(right k rem).1]

theorem Routes.left (rule : Routes x a d u v) (rem : k%2^d=x%2^d)
    (live : leftIndex k a d=3) : u=highBits k d ∧ u%2≠v%2 := by
  have eq := congrArg Prod.fst (rule.2.2 k rem)
  unfold leftIndex at live
  rw [Prod.fst,live,outcome] at eq
  split_ifs at eq <;> simp at eq; omega

theorem Routes.right (rule : Routes x a d u v) (rem : k%2^d=x%2^d)
    (live : rightIndex k a d=3) : v=highBits k d ∧ u%2≠v%2 := by
  have eq := congrArg Prod.snd (rule.2.2 k rem)
  unfold rightIndex at live
  rw [Prod.snd,live,outcome] at eq
  split_ifs at eq <;> simp at eq; omega

/-- Both child continuations on one allowance ending identify the
    two-bit test and the precise reflection failures on all lifts. -/
theorem from_controls (t : Transfer x a n p d) {s r : ℕ}
    (slow : s%2^d=x%2^d) (left : leftIndex s a d=3)
    (rlow : r%2^d=x%2^d) (right : rightIndex r a d=3) :
    Routes x a d (highBits s d) (highBits r d) ∧
    ∀ k l, k%2^d=x%2^d → ChildPair a d k l →
      (costAt k a d≠costAt l a d ↔ highBits k d%2=highBits r d%2) := by
  obtain ⟨u,v,rule,_,_,_,pass⟩ := prediction t
  obtain ⟨first,opp⟩ := rule.left slow left
  have next := (rule.right rlow right).1
  refine ⟨by rwa [← first,← next],fun k l rem pair => ?_⟩
  rw [pass k l rem pair,failures,mem_filter,mem_range,breaks,← next]
  have bound : highBits k d < 4 := Nat.mod_lt _ (by decide)
  omega

end Stripes.Continue
