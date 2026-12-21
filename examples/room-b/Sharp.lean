import Allocation

/- The sum of the independent local bounds is sharp simultaneously,
   including when the available choices per displayed cell are capped
   at two. Every displayed reading is kept for all later times. -/
noncomputable section
namespace Sharp
open GapWord Pattern Flow Hidden Earned Masks Finset Totals Packets Quota Survivors Plan
variable {μ : Tree} {w : Rates} {N D : ℕ} {b : Bool} {x y : Word → ℝ}

theorem equality (a : optimal w 0 N D) (h : Shows μ w) (g : FitsBoth b N x y)
    (arms : ∀ p : Word, p.length=N → D*hc μ p=x p ∧ D*ch μ p=y p)
    (p : Word) (l : p.length=N) : hasPair μ p + gone (x p) + gone (y p)=1 := by
  have u : 0<hc μ p ↔ x p≠0 := by
    rw [← (arms p l).1,mul_ne_zero_iff,and_iff_right (price a).ne']
    exact ⟨fun t => t.ne',fun t => lt_of_le_of_ne (h.nonneg _) t.symm⟩
  have v : 0<ch μ p ↔ y p≠0 := by
    rw [← (arms p l).2,mul_ne_zero_iff,and_iff_right (price a).ne']
    exact ⟨fun t => t.ne',fun t => lt_of_le_of_ne (h.nonneg _) t.symm⟩
  unfold hasPair gone
  rw [Together.on_both a h _ l,u,v]
  by_cases z : y p=0
  · simp [z,g.apart p l z]
  by_cases q : x p=0 <;> simp [z,q]

theorem at_row (a : optimal w 0 N D) (h : Shows μ w) (g : FitsBoth b N x y)
    (arms : ∀ p : Word, p.length=N → D*hc μ p=x p ∧ D*ch μ p=y p) (f : ℕ) :
    (∑ p∈byCount N f, hasPair μ p)=row b N f := by
  have eq : (∑ p∈byCount N f, (hasPair μ p + gone (x p) + gone (y p))) =
      ∑ _p∈byCount N f, (1:ℕ) :=
    sum_congr rfl fun p t => equality a h g arms p ((by_count _ _ _).mp t).1
  rw [sum_add_distrib,sum_add_distrib,first_total g.left,(g.right f).missing,
    sum_const,smul_eq_mul,mul_one,total_count] at eq
  unfold row
  omega

theorem attained (a : optimal w 0 N D) (b : Bool) :
    ∃ μ, keeps μ w N D ∧ (b=true → tagged μ N D) ∧
      Survivors.count μ N=Survivors.minimum b N ∧
      ∀ f, (∑ p∈byCount N f, hasPair μ p)=row b N f := by
  obtain ⟨x,y,plan⟩ := Plan.choose b N
  obtain ⟨μ,k,t,c⟩ := Allocation.realized a plan
  have each := at_row a k.shown plan c
  refine ⟨μ,k,t,?_,each⟩
  have map : ∀ p∈words N, changes p ∈ range (N+1) := by
    intro p e
    have l := (count_le p).trans (in_range p)
    exact mem_range.mpr (Nat.lt_succ_of_le (l.trans_eq ((membership p N).mp e)))
  rw [Survivors.count,← sum_fiberwise_of_maps_to map]
  exact sum_congr rfl fun f _ => each f

def outcomes (w : Rates) (N D : ℕ) (b : Bool) :=
  {s : ℕ | ∃ μ, keeps μ w N D ∧ (b=true → tagged μ N D) ∧ Survivors.count μ N=s}

theorem exact_minimum (m : RoomB.minimum w N D) (b : Bool) :
    IsLeast (outcomes w N D b) (Survivors.minimum b N) := by
  have a := RoomB.bridge.mp m
  obtain ⟨μ,k,t,c,_⟩ := attained a b
  refine ⟨⟨μ,k,t,c⟩,?_⟩
  rintro _ ⟨ν,u,g,rfl⟩
  exact Survivors.bound a u g

end Sharp
