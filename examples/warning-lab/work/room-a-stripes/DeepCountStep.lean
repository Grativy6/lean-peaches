import CountExtensions

noncomputable section
namespace Stripes.Deep
open Stripes.Continue Density Frequency Moments Reflection Finset

variable {a n p d m N k l x y z q i j u v e t g w : ℕ}

open scoped Classical

theorem Rule.stopped (rule : Rule x a d m y u v) (pos : 1 ≤ m)
    (same : u%2=v%2) (t g w : ℕ) :
    total x a d m y (t+1) g w=2*(4^t*g) := by
  have both := (four_cases rule.small rule.short).1
  have loss : 2*(4^t*g)=∑ _ ∈ paid u v, 4^t*g := by simp [both]
  rw [by_digit,loss,paid,sum_filter]
  apply sum_congr rfl
  intro i mem
  rw [rule.part_eq (mem_range.mp mem) pos,outcome,ite_eq_left same]
  split <;> simp

theorem Rule.growing (rule : Rule x a d m y u v) (pos : 1 ≤ m)
    (diff : u%2≠v%2) (t g w : ℕ) :
    total x a d m y (t+1) g w=2*(4^t*g)+
      total (child x d m u) a d (m+1) y t g w+
      total (child x d m v) a d (m+1) (y+2^m) t g w := by
  have ne : v≠u := fun eq => diff (by rw [eq])
  have both := (four_cases rule.small rule.short).1
  have single (f : ℕ → ℕ) (j : ℕ) (lt : j < 4) :
      f j = ∑ i ∈ range 4, if i=j then f i else 0 := by
    simp [lt]
  have loss : 2*(4^t*g)=∑ _ ∈ paid u v, 4^t*g := by simp [both]
  rw [by_digit,loss,paid,sum_filter,
    single (fun i => total (child x d m i) a d (m+1) y t g w) u rule.small,
    single (fun i => total (child x d m i) a d (m+1) (y+2^m) t g w) v rule.short,
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i mem
  rw [rule.part_eq (mem_range.mp mem) pos,outcome,ite_eq_right diff]
  by_cases eq : i=u
  · simp [eq,ne.symm]
  by_cases other : i=v
  · simp [other,ne]
  simp [eq,other]

theorem halt_count (b : Live x a n p d m y) (r : Reach d p (m+1) N)
    (halt : stops x a d p N m y) (t g w : ℕ) :
    total x a d m y (t+1) g w=2*(4^t*g) := by
  obtain ⟨u,v,rule,eq⟩ := b.classify r
  exact rule.stopped b.pos (eq.mp halt) t g w

theorem grow_count (b : Live x a n p d m y) (r : Reach d p (m+1) N)
    (grow : ¬stops x a d p N m y) :
    ∃ l z, Live l a n p d (m+1) y ∧ Live z a n p d (m+1) (y+2^m) ∧
      l%2^(widthAt d m)=x%2^(widthAt d m) ∧ z%2^(widthAt d m)=x%2^(widthAt d m) ∧
      ((stops l a d p N (m+1) y ↔ stops z a d p N (m+1) (y+2^m)) ↔ m=1) ∧
      ∀ t g w, total x a d m y (t+1) g w=2*(4^t*g)+total l a d (m+1) y t g w+
        total z a d (m+1) (y+2^m) t g w := by
  obtain ⟨u,v,rule,eq⟩ := b.classify r
  have diff := mt eq.mpr grow
  obtain ⟨left,right⟩ := rule.live (r.earlier (Nat.le_succ _)) b diff
  exact ⟨_,_,left,right,stays _ _ _,stays _ _ _,two_children b r rule diff,
    rule.growing b.pos diff⟩

end Stripes.Deep
