import AfterWords

noncomputable section
namespace Stripes.Continue
open Frequency Density Finset
open Window.Settling (cleared)
open scoped Classical

variable {a n p d k x u v : ℕ}

def paid (u v : ℕ) := (range 4).filter (fun i => outcome u v i=(1,1))

def separated (u v : ℕ) := (range 4).filter (fun i => outcome u v i=(2,2))

theorem four_cases (left : u < 4) (right : v < 4) :
    (paid u v).card=2 ∧
    (if u%2=v%2 then (separated u v).card=2
     else outcome u v u=(3,1) ∧ outcome u v v=(1,3) ∧ (separated u v).card=0) := by
  have test : ∀ l r : Fin 4, (paid l.val r.val).card=2 ∧
      (if l.val%2=r.val%2 then (separated l.val r.val).card=2
       else outcome l.val r.val l.val=(3,1) ∧ outcome l.val r.val r.val=(1,3) ∧
         (separated l.val r.val).card=0) := by decide +kernel
  exact test ⟨u,left⟩ ⟨v,right⟩

def costAt (k a d : ℕ) := loss (cleared k) (a+2^d) (d+1)

def Routes (x a d u v : ℕ) : Prop :=
  u < 4 ∧ v < 4 ∧ ∀ k, k%2^d=x%2^d →
    (symbol k (a+2^d) (d+2),symbol k (a+2^d+2^(d+1)) (d+2)) =
      outcome u v (highBits k d)

theorem Transfer.routes (t : Transfer x a n p d) : ∃ u v, Routes x a d u v := by
  obtain ⟨u,small,v,low,rule⟩ :=
    t.route le_rfl (two_more (by have := t.terms.1;omega : 5 ≤ d))
  exact ⟨u,v,small,low,rule⟩

theorem score (u v i : ℕ) (small : i < 4) :
    (outcome u v i).1+(outcome u v i).2+(if i ∈ paid u v then 2 else 0)=4 := by
  simp only [paid,mem_filter,mem_range,and_iff_right small]
  unfold outcome
  split_ifs <;> first | rfl | simp_all

theorem Routes.cost (rule : Routes x a d u v) (t : Transfer x a n p d)
    (rem : k%2^d=x%2^d) :
    costAt k a d=if highBits k d ∈ paid u v then 2 else 0 := by
  have now := t.move rem.symm
  have lo : a+2^d < 2^(d+1) := by have := t.seed.1;rw [pow_succ];omega
  have pay := Flow.balance k lo
  rw [now.triple,show d+1+1=d+2 by rfl] at pay
  have pair := rule.2.2 k rem
  have add := congrArg (fun z : ℕ × ℕ => z.1+z.2) pair
  dsimp only at add
  have little : highBits k d < 4 := Nat.mod_lt _ (by decide)
  have value := score u v _ little
  unfold costAt
  omega

def atNext (x a d : ℕ) :=
  (range 4).filter (fun i => costAt (x%2^d+2^d*i) a d=2)

theorem lift_bits (x d i : ℕ) (lt : i < 4) : highBits (x%2^d+2^d*i) d=i := by
  rw [highBits,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)),zero_add,Nat.mod_eq_of_lt lt]

theorem Routes.exact (rule : Routes x a d u v) (t : Transfer x a n p d) :
    atNext x a d=paid u v := by
  ext i
  rw [atNext,mem_filter,mem_range]
  by_cases lt : i < 4
  · have rem : (x%2^d+2^d*i)%2^d=x%2^d := by rw [Nat.add_mul_mod_self_left,Nat.mod_mod]
    rw [and_iff_right lt,rule.cost t rem,lift_bits _ _ _ lt]
    split
    · exact iff_of_true rfl (by assumption)
    · exact iff_of_false (by decide) (by assumption)
  · simp [lt,paid]

/-- Exactly half of each transferring class loses on the next
    split. The other high digits can be chosen arbitrarily. -/
theorem half (t : Transfer x a n p d) :
    (atNext x a d).card=2 ∧
      ∀ k, k%2^d=x%2^d → costAt k a d=if highBits k d ∈ atNext x a d then 2 else 0 := by
  obtain ⟨u,v,rule⟩ := t.routes
  rw [rule.exact t]
  exact ⟨(four_cases rule.1 rule.2.1).1,fun _ rem => rule.cost t rem⟩

end Stripes.Continue
