import DeepClass

noncomputable section
namespace Stripes.Deep
open Stripes.Continue Finset

variable {x a n p d m k y i u v : ℕ}

open scoped Classical

def extend (x e i : ℕ) := x%2^e+2^e*i

theorem stays (x e i : ℕ) : extend x e i%2^e=x%2^e := by
  rw [extend,Nat.add_mul_mod_self_left,Nat.mod_mod]

theorem short_extension (x e : ℕ) (lt : i < 4) : extend x e i < 2^(e+2) := by
  have small := Nat.mod_lt x (Nat.two_pow_pos e)
  have le := Nat.mul_le_mul_left (2^e) lt
  change _*(i+1) ≤ _ at le
  rw [Nat.mul_succ] at le
  rw [extend,pow_add]
  omega

def payments (x a d m y : ℕ) :=
  (range 4).filter (fun i => costAtNode (extend x (widthAt d m) i) a d m y=2)

theorem Rule.cost (rule : Rule x a d m y u v) (b : Band x a n p d m y)
    (hk : k%2^(widthAt d m)=x%2^(widthAt d m)) :
    costAtNode k a d m y=if highBits k (widthAt d m) ∈ paid u v then 2 else 0 := by
  have bill := (b k hk).balance
  have add := congrArg (fun z : ℕ × ℕ => z.1+z.2) (rule.rule _ hk)
  simp only [pairAt] at add
  have value := score u v (highBits k (widthAt d m)) (Nat.mod_lt _ (by decide))
  omega

theorem Rule.exact (rule : Rule x a d m y u v) (b : Band x a n p d m y) :
    payments x a d m y=paid u v := by
  ext i
  rw [payments,mem_filter,mem_range]
  by_cases lt : i < 4
  · rw [and_iff_right lt,rule.cost b (stays _ _ _),extend,lift_bits _ _ _ lt]
    split
    · exact iff_of_true rfl (by assumption)
    · exact iff_of_false (by decide) (by assumption)
  · simp [lt,paid]

/-- The number of extra decisions does not depend on the distance
    from the original transfer. A single index-three observation is
    enough to classify the losses for the entire allowance word. -/
theorem half (b : Live x a n p d m y) (cap : baseOrder d p+3*(m+1) < 2^d) :
    (payments x a d m y).card=2 ∧
    ∀ k, k%2^(widthAt d m)=x%2^(widthAt d m) →
      costAtNode k a d m y=if highBits k (widthAt d m) ∈ payments x a d m y then 2 else 0 := by
  have r := reach_of_lt b.root cap
  have band := b.band (r.earlier (Nat.le_succ _))
  obtain ⟨u,v,rule⟩ := band.rule r
  rw [rule.exact band]
  exact ⟨(four_cases rule.small rule.short).1,fun _ => rule.cost band⟩

end Stripes.Deep
