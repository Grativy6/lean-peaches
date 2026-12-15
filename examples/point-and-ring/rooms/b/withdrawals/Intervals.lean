import Directed

/-! Turn intervals on a chain of matched pressure times. The condition
on the forward steps is physical. The minimal-list result below is
independent of the application and holds for finite sets of checks. -/
namespace RingLab.Withdraw
open RingLab.Gauge RingLab.Mixture
open scoped Classical

theorem steps {F : World} (t : ℕ → Time) (align : ∀ i, endpoint (t i) = t (i+1))
    {i j : ℕ} (ij : i ≤ j)
    (paid : ∀ k, i ≤ k → k < j → reading (t k) F ≤ reading (t k) original) :
    bound F (t i) (t j) := by
  induction j,ij using Nat.le_induction with
  | base => simp [bound,record,turn]
  | succ j left ih =>
    have h := pressure_arc F (t j) (paid j left (by omega))
    rw [align] at h
    have lo := ih (fun k low high => paid k low (by omega))
    unfold bound at h lo ⊢
    rw [←join F (t i) (t j) (t (j+1)),←join original (t i) (t j) (t (j+1))]
    exact add_le_add lo h

theorem interval {F : World} (t : ℕ → Time) (align : ∀ i, endpoint (t i) = t (i+1))
    {i j : ℕ} (ij : i < j)
    (paid : ∀ k, i ≤ k → k < j → reading (t k) F ≤ reading (t k) original)
    (lower : record (t i) (t j) original ≤ record (t i) (t j) F) : recovered F := by
  apply close F (t i) (paid i le_rfl ij)
  rw [align,reverse]
  have h := steps (F:=F) t align (Nat.succ_le_of_lt ij)
    (fun k low high => paid k (by omega) high)
  rw [←join original (t i) (t (i+1)) (t j),←join F (t i) (t (i+1)) (t j)] at lower
  unfold bound at h
  linarith only [lower,h]

/-- The times 0,1,3 are relabeled by t ↦ a*t+c. A direct return or
the two-step return reaches the actual end of the long turn. -/
theorem affine_paths (a c : ℝ) :
    (1+2*c = 3*a+c ∨ 1+2*c = a+c ∧ 1+2*(a+c) = 3*a+c) ↔
    (3*a = 1+c ∨ a = 1+c) := by
  constructor
  · rintro (h|⟨h,_⟩)
    · exact .inl (by linarith)
    · exact .inr (by linarith)
  · rintro (h|h)
    · exact .inl (by linarith)
    · exact .inr ⟨by linarith,by linarith⟩

variable {α : Type*}

def survives (F : Finset α → Prop) (kept : Finset α) : Prop :=
  ∃ i, F i ∧ i ⊆ kept

def essential (F : Finset α → Prop) (i : Finset α) : Prop :=
  F i ∧ ∀ j, F j → j ⊆ i → i ⊆ j

theorem minimal_list (F : Finset α → Prop) (k : Finset α) :
    survives (essential F) k ↔ survives F k := by
  constructor
  · rintro ⟨i,h,s⟩
    exact ⟨i,h.1,s⟩
  · rintro ⟨i,h,s⟩
    let good := fun n : ℕ => ∃ j, F j ∧ j ⊆ k ∧ j.card = n
    have ex : ∃ n, good n := ⟨i.card,i,h,s,rfl⟩
    obtain ⟨j,fj,jk,c⟩ := Nat.find_spec ex
    refine ⟨j,⟨fj,?_⟩,jk⟩
    intro u fu uj
    have h : Nat.find ex ≤ u.card := Nat.find_min' ex ⟨u,fu,uj.trans jk,rfl⟩
    rw [←c] at h
    exact (Finset.eq_of_subset_of_card_le uj h).symm.subset

theorem recover_list (F : Finset α → Prop) (i : Finset α) :
    essential F i ↔ survives F i ∧ ∀ j, survives F j → j ⊆ i → i ⊆ j := by
  constructor
  · rintro ⟨f,h⟩
    refine ⟨⟨i,f,by rfl⟩,?_⟩
    rintro j ⟨u,g,uj⟩ ji
    exact (h u g (uj.trans ji)).trans uj
  · rintro ⟨⟨j,f,ji⟩,h⟩
    have ij := h j ⟨j,f,by rfl⟩ ji
    refine ⟨by rwa [Finset.Subset.antisymm ij ji],?_⟩
    exact fun u g ui => h u ⟨u,g,by rfl⟩ ui

/-- Exact classes for every possible withdrawal of pressure marks. -/
theorem same_answers (F G : Finset α → Prop) :
    survives F = survives G ↔ essential F = essential G := by
  constructor
  · intro eq
    funext i
    exact propext (by rw [recover_list,recover_list,eq])
  · intro eq
    funext i
    exact propext (by rw [←minimal_list F,←minimal_list G,eq])

/-- Allowing withdrawal of the turn channels too can recover each member. -/
theorem named_channels (F G : Finset α → Prop)
    (eq : ∀ keep : Finset α → Prop,
      survives (fun i => F i ∧ keep i) = survives (fun i => G i ∧ keep i)) :
    F = G := by
  funext i
  have a := congrFun (eq (fun j => j = i)) i
  simpa [survives] using a

#print axioms steps
#print axioms interval
#print axioms affine_paths
#print axioms minimal_list
#print axioms recover_list
#print axioms same_answers
#print axioms named_channels
end RingLab.Withdraw
