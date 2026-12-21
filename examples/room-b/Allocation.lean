import LiftPlan

/- Read the plan as hold multiplicities in the next decision cell.
   After H, the chosen left arm changes. After C, the chosen right
   arm holds. The quiet case is automatically neutral. -/
noncomputable section
namespace Allocation
open GapWord Pattern Masks Quota Pairing Finset Bundle Layer Earned Flow Packets Hidden Plan Totals
variable {N D : ℕ} {b : Bool} {w : Rates} {x y : Word → ℝ}

def schedule (x y : Word → ℝ) : Word → ℝ
  | [] => 1
  | false::p => 2-x p
  | true::p => y p

theorem translate (g : FitsBoth b N x y) (v : Word) (l : v.length=N+1) :
    valid (group v) (schedule x y) ∧ (b=true → bit (group v) (schedule x y)) := by
  cases v with
  | nil => simp at l
  | cons d p =>
    simp only [List.length_cons,Nat.succ.injEq] at l
    cases d
    · have inR := (in_range p).trans_eq l
      have h := g.left (GapWord.last p) (changes p)
      rw [group,List.length_cons,l,GapWord.last,changes,holding _ _ _ inR]
      refine ⟨⟨?_,?_⟩,?_⟩
      · intro u e
        obtain ⟨z,a,rfl⟩ := mem_image.mp e
        rcases h.legal.1 z a with t|t|t <;> rw [schedule,t] <;> norm_num
      · rw [sum_image (injective false).injOn,card_image_of_injective _ (injective false)]
        simp only [schedule,sum_sub_distrib,sum_const,nsmul_eq_mul,h.legal.2]
        ring
      intro e
      obtain ⟨i,j,t⟩ := h.tag e
      refine ⟨2-i,2-j,fun u h => ?_⟩
      obtain ⟨z,a,rfl⟩ := mem_image.mp h
      rcases t z a with q|q <;> rw [schedule,q] <;> simp
    have h := g.right (changes p)
    rw [group,List.length_cons,GapWord.last,changes,l,moving]
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro u e
      obtain ⟨z,a,rfl⟩ := mem_image.mp e
      exact h.legal.1 z a
    · rw [sum_image (injective true).injOn,card_image_of_injective _ (injective true)]
      exact h.legal.2
    intro e
    obtain ⟨i,j,t⟩ := h.tag e
    refine ⟨i,j,fun u h => ?_⟩
    obtain ⟨z,a,rfl⟩ := mem_image.mp h
    exact t z a

theorem realized (a : optimal w 0 N D) (g : FitsBoth b N x y) :
    ∃ μ, keeps μ w N D ∧ (b=true → tagged μ N D) ∧
      ∀ p : Word, p.length=N → D*hc μ p=x p ∧ D*ch μ p=y p := by
  have h : balanced (N+1) (schedule x y) := fun v l => (translate g v l).1
  refine ⟨_,LiftPlan.keeps_all a h,fun c => LiftPlan.tagged_all a h
    (fun v l => (translate g v l).2 c),fun p l => ?_⟩
  constructor
  · unfold hc
    rw [LiftPlan.new a h (by simp [l]),schedule]
    ring
  exact LiftPlan.old a h (u:=true::p) (by simp [l]) (by simp [GapWord.last])

end Allocation
